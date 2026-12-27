import JSP1045.PrymGraphConstant
import JSP1045.PrymArcTest

/-! A pointwise Hodge and de Rham identification with rational graphs
determines one common panel. Only the chosen base mark needs an
arithmetic graph test. -/
noncomputable section
set_option maxHeartbeats 360000
namespace JSP1045.Prym.Graph
open Matrix Function OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink FlagGeneration.CurveDetection
local notation "K" => ℚ_[2]
local notation "η" => algebraMap ℚ ℂ
local notation "ρ" => algebraMap ℚ ℚ_[2]
variable {H : Hall} {n m k : Type} [Fintype n] [Fintype m] [Fintype k]
    [DecidableEq n] [DecidableEq m] [DecidableEq k]

def subspace (X : Panel 2 H m) (M : Matrix m k H.A) (s : H.Mark) :=
  ((X.P s).val * M.map (H.eval s)).mulVecLin.range

theorem single_space (X : Panel 2 H m) (M : Matrix m k H.A) (c : Continuous X.P)
    (hm : ∀ s, Injective (M.map (H.eval s)).mulVec)
    (rat : ∀ s, ∃ B : Matrix m k ℚ, Injective B.mulVec ∧
      (B.map η).mulVecLin.range = subspace X M s)
    (s t : H.Mark) : subspace X M s = subspace X M t :=
  constant_graph ((Units.continuous_val.comp c).matrix_mul
    (continuous_matrix fun i j => (Sol.continuous_apply (M i j)).comp H.loc.continuous))
    (fun x => minj_mul (mulVec_injective_of_isUnit (X.P x).isUnit) (hm x)) rat s t

theorem family (X : Panel 2 H m) (Y : Panel 2 H n)
    (i : Matrix m k ℚ) (j : Matrix n k ℚ) (hi : Injective i.mulVec) (hj : Surjective j.mulVec)
    (s : H.Mark)
    (ar : ∀ (p : H.Route (H.loc s) (H.loc s)) (x : k → K), ∃ y,
      i.map ρ *ᵥ y = (X.tr s s p).val *ᵥ (i.map ρ *ᵥ x) ∧
      j.map ρ *ᵥ y = (Y.tr s s p).val *ᵥ (j.map ρ *ᵥ x))
    (c : Continuous (X.sum Y).P)
    (M : Matrix (m ⊕ n) k H.A) (hm : ∀ t, Injective (M.map (H.eval t)).mulVec)
    (base : subspace (X.sum Y) M s = ((fromRows i j).map η).mulVecLin.range)
    (test : ∀ t, ∃ B : Matrix (m ⊕ n) k ℚ, Injective B.mulVec ∧
      (B.map η).mulVecLin.range = subspace (X.sum Y) M t ∧
      ((X.sum Y).fiber t).IsSub (B.map η).mulVecLin.range) :
    ∃ (Z : Panel 2 H k) (a : Z.Map X) (d : Z.Map Y),
      a.Mono ∧ d.Epi ∧ a.β = i ∧ d.β = j := by
  choose B inj eq sub using test
  have e (t) := (single_space _ M c hm (fun t => ⟨B t,inj t,eq t⟩) t s).trans base
  refine panel X Y i j hi hj s ar ?_ M hm (fun t => (e t).le)
  intro t
  rw [← e t,← eq t]
  exact sub t

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.family
