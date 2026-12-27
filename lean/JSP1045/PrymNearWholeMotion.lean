import JSP1045.PrymNearBoundary

/-! Actual pathwise motion near every central parameter in the time chart. -/
noncomputable section
set_option maxHeartbeats 350000
namespace JSP1045.Prym.MarkedSmoothing
open AlgebraicGeometry CategoryTheory Scheme Function Set Filter Topology
open OAI.NumberTheory.Transcendence Cell PeriodBounds.MarkedSystems Betti
open OAI.AlgebraicGeometry.ZilberPink Jacobi
open Central Near
open scoped unitInterval

variable {K : Hall} {X : SNC K.A} {ι : Type} {z : ι → (SFT.base (Sp K.A) ⟶ X.U)}
    {N : ℕ} (Z : MarkedSmoothing X z N) (F : WholeCover Z.W Z.u Z.C)

theorem whole_motion [AnalyticMoves] [StiffGeometry] (E : Z.Split) (dim : ∀ x, X.U.π.rdim x = 1)
    (y : (Sp Z.C.Y.A).pt ℂ) (zero : Near.time Z.C y = 0) :
    ∃ V ∈ 𝓝 y, ∀ γ : C(I,(Sp Z.C.Y.A).pt ℂ), (∀ i, γ i ∈ V) → (∀ i, Near.time Z.C (γ i) = 0) →
      ∃ (J : Ribbon Z.C.forget.pt (Near.time Z.C)) (W : Windows F.curve.π.pt F.flip.hom.pt J),
        (∀ i, J.j (i,0) = γ i) ∧ W.Deletes (Z.retained F) ∧
        ∃ T ∈ 𝓝 (0 : ℂ), IsClosed T ∧ Motion W.r W.b T := by
  have := F.separated
  let := Fintype.ofFinite Z.C.ι
  have hp := StiffGeometry.proper F.curve.π
  have fin : {x | F.curve.π.pt x = y ∧ x ∉ Z.retained F}.Finite := by
    apply ((F.finite_nodes (Z.bar_dim dim) y).image Subtype.val).subset
    exact fun x h => ⟨⟨x,h.1⟩,Z.omitted_node F h.2,rfl⟩
  obtain ⟨V,hv,h⟩ := select_windows hp F.flip.hom.continuous_pt F.flip_inv (Z.retained_open F)
    (Z.retained_closed F E dim) (axis_time Z.C y) zero (compact_axes (axis_chart Z.C _))
    fin (fun _ e n => F.fixed_node e (Z.omitted_node F n)) (fun _ e n =>
      F.whole_chart (Z.bar_dim dim) (by rw [e]; exact zero) (Z.omitted_node F n))
  refine ⟨V,hv,fun γ a t => ?_⟩
  obtain ⟨J,W,g,u⟩ := h γ a t
  exact ⟨J,W,g,u,W.motion hp (F.whole_good (Z.bar_dim dim))⟩

end JSP1045.Prym.MarkedSmoothing
#print axioms JSP1045.Prym.MarkedSmoothing.whole_motion
