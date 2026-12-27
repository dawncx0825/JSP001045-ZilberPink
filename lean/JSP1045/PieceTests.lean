import JSP1045.PieceMatrix
import JSP1045.BettiTests

/-! Recover the comparison frame from a system of separating tests on
each piece of the parameter space. -/
noncomputable section
namespace JSP1045.PanelGrowth

open Set _root_.Topology Filter Matrix AlgebraicGeometry CategoryTheory Module
open scoped unitInterval
open OAI.NumberTheory.Transcendence Geo Cell
open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
open OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies
open OAI.AlgebraicGeometry.ZilberPink Jacobi.GrowthData Coefficients

variable {H : Hall} {V : Set H.Pt} {n : Type} [Fintype n] [DecidableEq n]
    {X : Cell (SchFT H.A)} {k : ℤ} {P : H.Mark → GL n ℂ}
    {q : Marking H n X k} {d : n → X.HN k} {m : ℕ}
local notation "pt" s:arg => H.seat (H.loc s)

structure PieceTests (V : Set H.Pt) (q : Marking H n X k) (d : n → X.HN k) (m : ℕ) where
  read (t : V) : X.HB (H.seat t.val) ℂ k →ₗ[ℂ] (Fin m → ℂ)
  separates (t) : Function.Injective (read t)
  flat (p : C(I,H.loc ⁻¹' V)) (i : Fin m) (j : n) :
    let w (z : H.loc ⁻¹' V) := read ⟨H.loc z.val,z.prop⟩
      (X.castB (pt z.val) k ℚ ℂ (q.b z.val j)) i
    w (p 0) = w (p 1)
  maj (i : Fin m) (j : n) :
    Maj (fun t : V => read t (X.periodN t.val.toRingHom k (d j)) i)

namespace PieceTests

def mat (h : PieceTests V q d m) (z : H.loc ⁻¹' V) : Matrix (Fin m) n ℂ :=
  .of fun i j => h.read ⟨H.loc z.val,z.prop⟩ (X.castB (pt z.val) k ℚ ℂ (q.b z.val j)) i

def left (M : Matrix (Fin m) n ℂ) : Matrix n (Fin m) ℂ :=
  Classical.epsilon fun B => B * M = 1

theorem recover {Y : Type} [AddCommGroup Y] [Module ℂ Y]
    (b : n → Y) (hb : FormsBasis ℂ b) (r : Y →ₗ[ℂ] (Fin m → ℂ))
    (hr : Function.Injective r) (v : n → Y) (M : Matrix n n ℂ)
    (e : Expresses M v b) :
    M = left (Matrix.of (fun i j => r (b j) i)) * Matrix.of (fun i j => r (v j) i) := by
  let A : Matrix (Fin m) n ℂ := Matrix.of fun i j => r (b j) i
  have l : left A * A = 1 := by
    apply Classical.epsilon_spec (p := fun B : Matrix n (Fin m) ℂ => B * A = 1)
    apply Groups.minj_iff_leftInverse.mp
    have a (y : n → ℂ) : A *ᵥ y = r (Fintype.linearCombination ℂ b y) := by
      ext i
      simp only [Fintype.linearCombination_apply,map_sum,map_smul,Finset.sum_apply,
        Pi.smul_apply,smul_eq_mul,Matrix.mulVec,dotProduct,A,Matrix.of_apply,mul_comm]
    intro x y hxy
    rw [a,a] at hxy
    exact hb.bijective_linearCombination.injective (hr hxy)
  have c : Matrix.of (fun i j => r (v j) i) = A * M := by
    ext i j
    have t := congrFun ((e.map r).eq j) i
    simpa only [Function.comp_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
      Matrix.mul_apply,A,Matrix.of_apply,mul_comm] using t
  rw [c, ← Matrix.mul_assoc,l,Matrix.one_mul]

def measure (h : PieceTests V q d m) (t : V) : Matrix (Fin m) n ℂ :=
  .of fun i j => h.read t (X.periodN t.val.toRingHom k (d j)) i

theorem reconstruct [HBFinite] (hp : ∀ s, FitsPeriod (pt s) (q.b s) d (P s))
    (h : PieceTests V q d m) (z : H.loc ⁻¹' V) :
    (P z.val).val = left (h.mat z) * h.measure ⟨H.loc z.val,z.prop⟩ := by
  unfold measure
  dsimp only
  have e := FitsPeriod.expresses (s := (H.loc z.val).toRingHom) (hp z.val)
  exact recover _ (cast_basis (q.b z.val)) (h.read ⟨H.loc z.val,z.prop⟩) (h.separates _) _ _ e

omit [Fintype n] [DecidableEq n] in
theorem flat_mat (h : PieceTests V q d m) (p : C(I,H.loc ⁻¹' V)) :
    h.mat (p 0) = h.mat (p 1) := by
  ext i j
  exact h.flat p i j

omit [Fintype n] [DecidableEq n] in
theorem maj_mat (h : PieceTests V q d m) (i j) :
    Maj (fun t => h.measure t i j) := h.maj i j

theorem bound [HBFinite] (hp : ∀ s, FitsPeriod (pt s) (q.b s) d (P s))
    (h : PieceTests V q d m) : PieceBound H V (frameSize P) := by
  exact piece_matrix (H := H) (P := P) (V := V) h.measure h.maj_mat
    (fun z => left (h.mat z)) (fun p => congrArg left (h.flat_mat p)) (fun z => h.reconstruct hp z)

theorem moderate [HBFinite] {W : Panel 2 H n} (hv : W.Sound) (hi : W.BettiIntegral)
    (hp : ∀ s, FitsPeriod (pt s) (q.b s) d (W.P s))
    {A : Type} [Finite A] {U : A → Set H.Pt} (su : ∀ a, SA univ (· ∈ U a))
    (cov : ∀ t, ∃ a, t ∈ U a)
    (h : ∀ a, ∃ m, Nonempty (PieceTests (U a) q d m)) : Moderate W.P := by
  apply SemiBound.moderate hv hi
  refine PieceBound.join su cov (fun a => ?_)
  obtain ⟨_,⟨t⟩⟩ := h a
  exact t.bound hp

end PieceTests
end JSP1045.PanelGrowth
#print axioms JSP1045.PanelGrowth.PieceTests.moderate
