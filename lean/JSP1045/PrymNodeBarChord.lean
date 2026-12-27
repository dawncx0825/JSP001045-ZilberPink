import JSP1045.PrymNodeExactDisk

/-! A chord on the compact curve stays inside the prescribed algebraic
open set, including when it runs through a point of the marked divisor. -/
noncomputable section
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Scheme Filter _root_.Topology Metric
open OAI.NumberTheory.Transcendence LogFam LogSch Analytic Betti
open Neck
open scoped unitInterval
local notation "D" => ℂ × ℂ
variable {K : Type} [Field K] {P : SNC K} {G : D → P.bar.X.pt ℂ} {b : (Sp K).pt ℂ}
    {U : TopologicalSpace.Opens P.bar.X} {R : ℝ} {l r : ℂ}

theorem bar_chord
    (good : ∀ z ∈ ball (0:D) R, ContinuousAt G z ∧ P.bar.π.pt (G z) = b ∧
      (G z).support ∈ U) (hl : ‖l‖ < R) (hr : ‖r‖ < R) :
    ∃ (x y : P.bar.π.An b) (γ : Path x y), x.val.support ∈ U ∧ y.val.support ∈ U ∧
      ∀ t : I, (γ t).val = G (chord l r 0 t) := by
  have hz : ‖(0:ℂ)‖ < R := by rw [norm_zero];exact (norm_nonneg _).trans_lt hl
  have m (i : I) := good _ (chord_in hl hr hz i.prop)
  let p (i : I) : P.bar.π.An b := ⟨G (chord l r 0 i),(m i).2.1⟩
  have hp : Continuous p := by
    apply continuous_iff_continuousAt.mpr
    intro i
    apply Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
    exact (m i).1.comp (f := fun j : I => chord l r 0 j)
      ((chord_cont l r 0).comp continuous_subtype_val).continuousAt
  exact ⟨p 0,p 1,⟨⟨p,hp⟩,rfl,rfl⟩,(m 0).2.2,(m 1).2.2,fun _ => rfl⟩

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.bar_chord
