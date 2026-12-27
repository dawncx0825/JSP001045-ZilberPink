import JSP1045.PrymPathCell
import JSP1045.PrymDivMarkLoop
import JSP1045.PrymDivMatrix
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! A scalar centralizer for singular cohomology gives the same
centralizer for the geometric action on p-adic coordinates. -/
noncomputable section
namespace JSP1045.Prym
open AlgebraicGeometry CategoryTheory SFT Matrix
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies

variable {K L G n : Type} [Field K] [Field L] [Algebra K L] [Fintype n] [DecidableEq n]

private def entry {U V : Type} [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    (f : U →ₗ[K] V) : (n → U) →ₗ[K] (n → V) where
  toFun x i := f (x i)
  map_add' _ _ := funext fun _ => map_add f _ _
  map_smul' _ _ := funext fun _ => map_smul f _ _

omit [DecidableEq n] in
private lemma read_matrix (A : Matrix n n K) (f : L →ₗ[K] K) (x : n → L) :
    entry f (A.map (algebraMap K L) *ᵥ x) = A *ᵥ entry f x := by
  ext i
  simp only [entry,LinearMap.coe_mk,AddHom.coe_mk,mulVec,dotProduct,map_apply,map_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [← Algebra.smul_def,map_smul,smul_eq_mul]

theorem Scalars.extend {A : G → (n → K) ≃ₗ[K] (n → K)}
    {B : G → (n → L) ≃ₗ[L] (n → L)} (sc : Scalars K A) (M : G → Matrix n n K)
    (ha : ∀ g x, A g x = M g *ᵥ x)
    (hb : ∀ g x, B g x = (M g).map (algebraMap K L) *ᵥ x) : Scalars L B := by
  intro T commute
  cases isEmpty_or_nonempty n with
  | inl e => exact ⟨0,fun _ => Subsingleton.elim ..⟩
  | inr e =>
    obtain ⟨i⟩ := e
    let j : (n → K) →ₗ[K] (n → L) := entry (Algebra.linearMap K L)
    have first (g) (x) : j (A g x) = B g (j x) := by
      rw [ha,hb]
      ext a
      exact RingHom.map_mulVec (algebraMap K L) (M g) x a
    have vals (f : L →ₗ[K] K) : ∃ c : K, ∀ v, entry f (T (j v)) = c • v := by
      refine sc ((entry f).comp ((T.restrictScalars K).comp j)) ?_
      intro g v
      change entry f (T (j (A g v))) = A g (entry f (T (j v)))
      rw [first,commute,hb,ha,read_matrix]
    have base (k : n) : j (Pi.single k 1) = Pi.single k 1 := by
      ext a
      change algebraMap K L ((Pi.single k 1 : n → K) a) = _
      simp [Pi.single_apply,apply_ite]
    let c := T (Pi.single i 1) i
    have col (k : n) : T (Pi.single k 1) = c • Pi.single k 1 := by
      ext a
      apply sub_eq_zero.mp
      apply (Module.forall_dual_apply_eq_zero_iff K _).mp
      intro f
      obtain ⟨r,h⟩ := vals f
      have row (k a : n) : f (T (Pi.single k 1) a) = r * (Pi.single k 1 : n → K) a := by
        have h' := h (Pi.single k 1)
        rw [base] at h'
        exact congrFun h' a
      rw [map_sub,row]
      have fc : f c = r := by simpa only [Pi.single_eq_same,mul_one] using row i i
      by_cases e : a = k
      · subst a
        rw [Pi.single_eq_same,mul_one,Pi.smul_apply,Pi.single_eq_same,smul_eq_mul,mul_one,fc,sub_self]
      · rw [Pi.single_eq_of_ne e,mul_zero,Pi.smul_apply,Pi.single_eq_of_ne e,smul_zero,map_zero,sub_self]
    refine ⟨c, fun v => ?_⟩
    rw [pi_eq_sum_univ' v,map_sum,Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [map_smul,col,smul_comm]

variable {p : ℕ} [Fact p.Prime] {H : Hall} {Z : Cell (SchFT H.A)} {i : ℤ}
    {m : Marking H n Z i} {X : ArithmeticSystem 2 H n}

def bettiAction (X : ArithmeticSystem p H n) (s : H.Mark)
    (q : Path.Homotopic.Quotient (H.loc s) (H.loc s)) : (n → ℚ) ≃ₗ[ℚ] (n → ℚ) :=
  let M := X.betti s s q
  LinearEquiv.ofBijective M.val.mulVecLin
    ⟨mulVec_injective_iff_isUnit.mpr M.isUnit,mulVec_surjective_iff_isUnit.mpr M.isUnit⟩

theorem adic_scalars (h : Z.Stiff (anOver _) H.seat) (frame : m.DefinesArithmeticTransport X)
    (s : H.Mark) (sc : Scalars ℚ
      (fun q : Path.Homotopic.Quotient (H.loc s) (H.loc s) => h.tr ℚ i q)) :
    Scalars ℚ_[2] (sailAction X s) := by
  have b : Scalars ℚ (bettiAction X s) := by
    apply sc.transport id (m.b s).equivFun
    intro q v
    induction q with | mk q =>
      apply (m.b s).equivFun.symm.injective
      rw [LinearEquiv.symm_apply_apply]
      let T := h.tr ℚ i (.mk q)
      have t := expressed (T := T.toLinearMap) (b := m.b s) (frame_loop h frame s q)
        ((m.b s).equivFun v)
      have eq (y) : Fintype.linearCombination ℚ (m.b s) y = (m.b s).equivFun.symm y :=
        ((m.b s).equivFun_symm_apply y).symm
      rw [eq,eq,LinearEquiv.symm_apply_apply] at t
      exact t
  apply b.extend (fun q => (X.betti s s q).val) (fun _ _ => rfl)
  intro q y
  change (X.tr s s (H.sail q)).val *ᵥ y = _
  rw [← X.map_betti]
  rfl

end JSP1045.Prym
#print axioms JSP1045.Prym.Scalars.extend
#print axioms JSP1045.Prym.adic_scalars
