import JSP1045.PeriodIntegrals
import JSP1045.RelativeGrowth
import OAI.NumberTheory.Transcendence.Groups.RSys.RectField

/-! Recover the columns of the comparison matrix from a separating
system of path evaluations. No choice of a basis of relative paths and
no uniform bound on the inverses of the measuring matrices is required. -/
noncomputable section
namespace JSP1045.PanelGrowth

open AlgebraicGeometry CategoryTheory Matrix Module Set
open OAI.NumberTheory.Transcendence Geo Cell
open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
open OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies
open OAI.AlgebraicGeometry.ZilberPink.Coefficients

variable {H : Hall} {A : Type} [SACoord A] [TopologicalSpace A] {m : ℕ}
    {n : Type} [Fintype n] [DecidableEq n]
    {X : Cell (SchFT H.A)} {k : ℤ} {P : H.Mark → GL n ℂ}
    {p : PathFamily H A m} {q : Marking H n X k} {v : X.HN k}
local notation "pt" s:arg => H.seat (H.loc s)

structure Tests (p : PathFamily H A m) (q : Marking H n X k) (v : X.HN k) where
  read (z : H.Pt × A) : X.HB (H.seat z.1) ℂ k →ₗ[ℂ] (Fin m → ℂ)
  separates (z) : p.ok z → Function.Injective (read z)
  flat : IsLocallyConstant (fun z : markedSet p.paths =>
    Matrix.of fun i j => read (H.loc z.val.1,z.val.2)
      (X.castB (pt z.val.1) k ℚ ℂ (q.b z.val.1 j)) i)
  integral (s a) : p.ok (H.loc s,a) → ∀ i,
    read (H.loc s,a) (X.periodN (H.eval s) k v) i = p.period i (H.loc s,a)

namespace Tests

def mat (h : Tests p q v) (z : H.Mark × A) : Matrix (Fin m) n ℂ :=
  .of fun i j => h.read (H.loc z.1,z.2) (X.castB (pt z.1) k ℚ ℂ (q.b z.1 j)) i

private def left (M : Matrix (Fin m) n ℂ) : Matrix n (Fin m) ℂ :=
  Classical.epsilon fun B => B * M = 1

theorem cancel [HBFinite] (h : Tests p q v) (s : H.Mark) (a : A) (ha : p.ok (H.loc s,a)) :
    left (h.mat (s,a)) * h.mat (s,a) = 1 := by
  apply Classical.epsilon_spec (p := fun B : Matrix n (Fin m) ℂ => B * h.mat (s,a) = 1)
  apply Groups.minj_iff_leftInverse.mp
  let b := X.castB (pt s) k ℚ ℂ ∘ q.b s
  have e (y : n → ℂ) : h.mat (s,a) *ᵥ y =
      h.read (H.loc s,a) (Fintype.linearCombination ℂ b y) := by
    ext i
    simp only [Fintype.linearCombination_apply,map_sum,map_smul,Finset.sum_apply,
      Pi.smul_apply,smul_eq_mul,Matrix.mulVec,dotProduct,mat,Matrix.of_apply,b,
      Function.comp_apply,mul_comm]
  intro x y hxy
  rw [e,e] at hxy
  exact (cast_basis (q.b s)).bijective_linearCombination.injective
    (h.separates _ ha hxy)

def readings [HBFinite] {d : n → X.HN k}
    (hp : ∀ s, FitsPeriod (pt s) (q.b s) d (P s))
    {j : n} (h : Tests p q (d j)) (i : n) : p.Reads (fun s => (P s).val i j) where
  w r z := left (h.mat z) i r
  flat r := h.flat.comp (fun M => left M i r)
  eval s a ha := by
    have e := FitsPeriod.expresses (s := H.eval s) (hp s)
    have u (r : Fin m) : p.period r (H.loc s,a) = (h.mat (s,a) * (P s).val) r j := by
      rw [← h.integral s a ha r]
      have t := congrFun ((e.map (h.read (H.loc s,a))).eq j) r
      simpa only [Function.comp_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
        Matrix.mul_apply,mat,Matrix.of_apply,mul_comm] using! t
    simp_rw [u]
    change _ = (left (h.mat (s,a)) * (h.mat (s,a) * (P s).val)) i j
    rw [← Matrix.mul_assoc,h.cancel s a ha,Matrix.one_mul]

end Tests

theorem upper_betti [HBFinite] {d : n → X.HN k}
    (hp : ∀ s, FitsPeriod (pt s) (q.b s) d (P s))
    (h : ∀ j, ∃ (A : Type) (_ : SACoord A) (_ : TopologicalSpace A)
      (_ : SASpace univ A) (m : ℕ) (p : PathFamily H A m), Nonempty (Tests p q (d j))) :
    Upper P := by
  apply upper_periods
  intro i j
  obtain ⟨A,a,t,u,m,p,⟨r⟩⟩ := h j
  exact ⟨A,a,t,u,m,p,⟨r.readings hp i⟩⟩

end JSP1045.PanelGrowth
#print axioms JSP1045.PanelGrowth.upper_betti
