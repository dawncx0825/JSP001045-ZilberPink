import JSP1045.PrymNormalizeGraph
import JSP1045.PrymActualRead

/-! In the actual smoothable double cover the graph kernel contains
every relative class that dies away from a finite set. The argument
allows either the whole set of nodes or just the boundary nodes. -/
noncomputable section
set_option maxHeartbeats 380000
namespace JSP1045.Prym.Central
open Set Function Filter _root_.Topology
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence Betti Cell Analytic
open Near

variable {T : Scheme.{0}} {X : SFT T} {L : X.X.Line} {a : X.X.Raw}
    (D : DoubleCover L (a^2)) (ha : L.Reg a) (s : T.pt ℂ)
    {M : Type} [TopologicalSpace M] {p : C(M,ℂ)}
    (h : (total D ha).pt s ≃ₜ fiber p 0)

lemma graph_of_puncture [Smooth X.π] (dim : ∀ x, X.π.rdim x = 1)
    {E : Set M} (fin : E.Finite) (y : H p 0)
    (x : (pair (glue D ha)).HB s ℚ 1)
    (hy : pullH ℚ (⟨h,h.continuous⟩ : C(_, _)) 1 y = into D ha s x)
    (kill : puncture p E y = 0) :
    forgetB s ℚ 1 (glue D ha) x = 0 := by
  let P : Set ((total D ha).pt s) := (Subtype.val ∘ h) ⁻¹' E
  have pf : P.Finite := fin.preimage (Subtype.val_injective.comp h.injective).injOn
  let g : C(↥(Pᶜ),punct p E) := ⟨fun u => ⟨(h u).val,(h u).prop,u.prop⟩,
    (continuous_subtype_val.comp (h.continuous.comp continuous_subtype_val)).subtype_mk _⟩
  refine graph_of_vanishing s D ha ?dim pf x ?kill
  case kill =>
    rw [← hy,← pullH_comp_apply]
    exact (pullH_comp_apply ℚ (Support.inc (show punct p E ⊆ fiber p 0 from diff_subset))
      g y).trans ((congrArg (pullH ℚ g 1) kill).trans (map_zero _))
  case dim =>
    intro u
    rw [Scheme.Hom.cdim_an,dim]
    exact zero_lt_one

end JSP1045.Prym.Central
#print axioms JSP1045.Prym.Central.graph_of_puncture
