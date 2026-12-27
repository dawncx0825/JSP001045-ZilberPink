import JSP1045.PrymFilLine
import JSP1045.PrymRayShrink

/-! A rational period column is constant on the connected marking.
Only one point needs a nonvanishing and arithmetic test. -/
noncomputable section
set_option maxHeartbeats 300000
namespace JSP1045.Prym.TwoStep
open Matrix Function OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Coefficients
local notation "η" => algebraMap ℚ ℂ
local notation "ρ" => algebraMap ℚ ℚ_[2]
variable {n : Type} [Fintype n] [DecidableEq n] {H : Hall}

theorem rational_unit (X : Panel 2 H n) (cont : Continuous X.P)
    (short : ∀ s, (X.fiber s).F 0 = ⊤ ∧ (X.fiber s).F 2 = ⊥)
    (d : n → H.A) (rat : ∀ s, ∃ v : n → ℚ, (X.P s).val *ᵥ (H.eval s ∘ d) = η ∘ v)
    (s : H.Mark) (v : n → ℚ) (nz : v ≠ 0)
    (ar : ∀ r, (X.tr s s r).val *ᵥ (ρ ∘ v) = ρ ∘ v)
    (wt : η ∘ v ∈ (X.fiber s).W 0)
    (cmp : (X.P s).val *ᵥ (H.eval s ∘ d) = η ∘ v) : HasUnit (m := FI.of n) X := by
  refine has_unit X (fun i => (short i).1) (fun i => (short i).2) v d nz ?_ ?_ ?_
  · intro u t p
    have h := ar (Ray.close s p)
    rw [Ray.close,X.tr_trans s t s,X.tr_trans s u t] at h
    simpa only [Ray.track,X.tr_sail,one_mul,mul_one] using h
  · rw [X.weight H.zero s]
    exact wt
  let f := fun t => (X.P t).val *ᵥ (H.eval t ∘ d)
  have h : Continuous f := ((Units.continuous_iff.mp cont).1).matrix_mulVec
    (continuous_pi fun i => (Sol.continuous_apply (d i)).comp H.loc.continuous)
  let g : (n → ℚ) → n → ℂ := fun x => η ∘ x
  have sub : Set.range f ⊆ Set.range g := by
    rintro _ ⟨t,rfl⟩
    obtain ⟨x,e⟩ := rat t
    exact ⟨x,e.symm⟩
  have k := (Set.countable_range g).isTotallyDisconnected _ sub (isPreconnected_range h)
  intro t
  exact (k (Set.mem_range_self t) (Set.mem_range_self s)).trans cmp
end JSP1045.Prym.TwoStep
#print axioms JSP1045.Prym.TwoStep.rational_unit
