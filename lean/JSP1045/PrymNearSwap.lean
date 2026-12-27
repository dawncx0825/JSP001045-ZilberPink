import JSP1045.PrymNearAtlas

noncomputable section
namespace JSP1045.Prym.Near
variable {X : Type} [TopologicalSpace X]

def SwapChart (p : C(X,ℂ)) (d : C(X,X)) (x : X) : Prop :=
  ∃ e : OpenPartialHomeomorph X (ℂ × ℂ), x ∈ e.source ∧ e x = 0 ∧
    ∀ z ∈ e.source, p z = (e z).1 * (e z).2 ∧ d z ∈ e.source ∧ e (d z) = (e z).swap

end JSP1045.Prym.Near
