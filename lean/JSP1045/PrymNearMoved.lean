import JSP1045.PrymNearInto

/-! Push the normalized injection through the chosen geometric
identification of the open central fiber. -/
noncomputable section
namespace JSP1045.Prym.Central
open AlgebraicGeometry CategoryTheory Function Set
open OAI.NumberTheory.Transcendence Betti Cell

variable {T : Scheme.{0}} {X : SFT T} {L : X.X.Line} {s : X.X.Raw}
    (D : DoubleCover L (s^2)) (hs : L.Reg s) (z : T.pt ℂ)
    {Y : Type} [TopologicalSpace Y] (g : (total D hs).pt z ≃ₜ Y)

def fromView {U V : Type} [TopologicalSpace U] [TopologicalSpace V] (u : U ≃ₜ V) : C(V,U) :=
  ⟨u.symm,u.symm.continuous⟩

def moved : (pair (glue D hs)).HB z ℚ 1 →ₗ[ℚ] cohom ℚ Y 1 :=
  (pullH ℚ (fromView g) 1).comp (into D hs z)

lemma moved_spec (d : C(Y,Y)) (h : ∀ v, g ((switch D hs).an z v) = d (g v)) :
    Injective (moved D hs z g) ∧
      ∀ y, y ∈ range (moved D hs z g) ↔ pullH ℚ d 1 y = -y := by
  obtain ⟨i,eq⟩ := into_spec D hs z
  have b := pullH_bijective ℚ (fromView g) g.symm.isHomeomorph 1
  refine ⟨b.1.comp i,fun y => ?_⟩
  obtain ⟨x,rfl⟩ := b.2 y
  have comm : (fromView g).comp d = ((switch D hs).an z).comp (fromView g) := by
    apply ContinuousMap.ext
    intro a
    obtain ⟨v,rfl⟩ := g.surjective a
    change g.symm (d (g v)) = (switch D hs).an z (g.symm (g v))
    rw [← h,g.symm_apply_apply,g.symm_apply_apply]
  rw [← pullH_comp_apply,comm,pullH_comp_apply,← map_neg,b.1.eq_iff,← eq]
  exact ⟨fun ⟨a,ha⟩ => ⟨a,b.1 ha⟩,fun ⟨a,ha⟩ =>
    ⟨a,congrArg (pullH ℚ (fromView g) 1) ha⟩⟩

end JSP1045.Prym.Central
#print axioms JSP1045.Prym.Central.moved_spec
