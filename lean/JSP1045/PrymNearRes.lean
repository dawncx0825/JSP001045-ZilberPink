import JSP1045.PrymNearDisjoint

/-! The two elementary directions of specialization as statements
about the relative classes. Shrinking the tube is allowed. -/
noncomputable section
namespace JSP1045.Prym.Near
open Set Function Filter Topology
open OAI.NumberTheory.Transcendence Betti MumfordTate.M
open scoped unitInterval

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def boundary (s : Set X) := δH ℚ (subVal s) (show (1 : ℤ)+1=2 by decide)

lemma boundary_pull {s : Set X} {t : Set Y} (f : C(X,Y)) (h : MapsTo f s t)
    (x : cohom ℚ t 1) :
    subPull ℚ f h 2 (boundary t x) = boundary s (pullH ℚ (subMap f h) 1 x) :=
  relPullH_δH ℚ _ _ f (subMap f h) rfl _ x

lemma lift_of_zero {s u : Set X} (h : s ⊆ u) (x : cohom ℚ s 1)
    (hx : Support.res ℚ u s 2 (boundary s x) = 0) :
    x ∈ range (pullH ℚ (Support.inc h) 1) := by
  let d : C(s,Support.part u s) := ⟨fun z => ⟨⟨z.1,h z.2⟩,z.2⟩,by fun_prop⟩
  let e := subMap (subVal u) (mapsTo_preimage _ s)
  have eq : e.comp d = .id _ := rfl
  have eq' : (subVal _).comp d = Support.inc h := rfl
  unfold Support.res at hx
  rw [boundary_pull] at hx
  obtain ⟨z,hz⟩ := (exact_pullH_δH ℚ _ (show (1:ℤ)+1=2 by decide) _).mp hx
  refine ⟨z,?_⟩
  rw [← eq',pullH_comp_apply,hz]
  change pullH ℚ d _ (pullH ℚ e _ x) = x
  rw [← pullH_comp_apply,eq,pullH_id]
  rfl

lemma zero_of_relative {s u v : Set X} (h : v ⊆ u) (x : cohom ℚ X 1)
    (hx : pullH ℚ (subVal s) 1 x = 0)
    (hz : ∀ y : subH ℚ s 1, Support.res ℚ u s 1 y = 0) :
    pullH ℚ (subVal v) 1 x = 0 := by
  obtain ⟨y,rfl⟩ := (exact_πH_pullH ℚ (subVal s) 1 _).mp hx
  have e := πH_relPullH ℚ (subVal (Support.part u s)) (subVal s)
    (subVal u) (subMap (subVal u) (mapsTo_preimage _ s)) rfl y
  change πH ℚ _ 1 (Support.res ℚ u s 1 y) = _ at e
  rw [hz,map_zero] at e
  have l : (subVal u).comp (Support.inc h) = subVal v := rfl
  rw [← l,pullH_comp_apply,← e,map_zero]

end JSP1045.Prym.Near
#print axioms JSP1045.Prym.Near.zero_of_relative
#print axioms JSP1045.Prym.Near.lift_of_zero
