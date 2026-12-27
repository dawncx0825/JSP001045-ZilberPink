import JSP1045.PrymVanInfinity

/-! Detect variation on a double cover via the deck involution.
All cohomological inputs are expressed in degree one. -/
noncomputable section
namespace JSP1045.Prym.Vanishing
open OAI.NumberTheory.Transcendence MumfordTate.M
open Set Function Filter Topology Betti Pencil Milnor Curves Plane VanPacket Module
open scoped unitInterval

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
    {F : VanPacket X (B × ℂ)} {s : B} {N : Set (F.PB s)} {a b : F.good}

structure Deck (F : VanPacket X (B × ℂ)) where
  map : C(X,X)
  base (x) : F.f (map x) = F.f x
  sq (x) : map (map x) = x

namespace Deck
variable (d : Deck F)

def fiber (a : F.good) : C(F.Y a,F.Y a) :=
  subMap d.map (fun x (h : F.f x = a.val) => (d.base x).trans h)

abbrev star (a : F.good) := pullH ℚ (d.fiber a) 1

lemma star_sq (x : cohom ℚ (F.Y a) 1) : d.star a (d.star a x) = x := by
  rw [star,← pullH_comp_apply,show (d.fiber a).comp (d.fiber a) = .id _ from
    ContinuousMap.ext fun _ => Subtype.ext (d.sq _),pullH_id]
  rfl

lemma commute (q : Path a b) (x : cohom ℚ (F.Y a) 1) :
    d.star b (pullH ℚ (F.route q) 1 x) = pullH ℚ (F.route q) 1 (d.star a x) := by
  let g := q.toContinuousMap
  let D : C(F.probe g,F.probe g) :=
    ⟨fun z => ⟨(d.map z.val.1,z.val.2),(d.base _).trans z.prop⟩,by fun_prop⟩
  let i := F.atFiber g 0 q.source
  let j := F.atFiber g 1 q.target
  obtain ⟨u,hu,eu⟩ := probe_ends q x
  obtain ⟨v,hv,ev⟩ := probe_ends q (d.star a x)
  have h : pullH ℚ D 1 u = v := by
    apply (F.bijective_atFiber ℚ 1 g 0 (.interval _) q.source).1
    change pullH ℚ i 1 _ = pullH ℚ i 1 _
    rw [← pullH_comp_apply,show D.comp i = i.comp (d.fiber a) from rfl,pullH_comp_apply]
    exact (congrArg (d.star a) hu).trans hv.symm
  rw [← eu,← ev,← h]
  change pullH ℚ (d.fiber b) 1 (pullH ℚ j 1 u) = pullH ℚ j 1 (pullH ℚ D 1 u)
  rw [← pullH_comp_apply,← pullH_comp_apply]
  rfl

/-- The ambient classes are exactly the deck invariants. -/
def Ambient : Prop :=
  ∀ a, ∀ y, d.star a y = y ↔ toKernel F a y = 0

variable {d}

lemma Ambient.detect (h : d.Ambient) (a : F.good) (q : Path a a)
    (triv : ∀ x, F.tr ℚ 2 (.mk q) x = x)
    (y : cohom ℚ (F.Y a) 1) : pullH ℚ (F.route q) 1 y = y := by
  let u := pullH ℚ (F.route q) 1
  have eq : d.star a (u y - y) = u y - y := (h _ _).mpr (by
    dsimp only [u]
    rw [map_sub,← action_toKernel,sub_eq_zero]
    exact Subtype.ext (triv _))
  have hy : u (d.star a y + y) = d.star a y + y := by
    have hz := (h a (d.star a y + y)).mp (by rw [map_add,d.star_sq,add_comm])
    obtain ⟨x,hx⟩ := (toKernel_zero _).mp hz
    rw [← hx]
    exact F.pullH_route_total ..
  have hu : d.star a (u y) = u (d.star a y) := d.commute q y
  rw [map_sub,hu] at eq
  rw [map_add] at hy
  change u y = y
  have h2 : (2:ℚ) • (u y - y) = 0 := by
    rw [two_smul]
    calc
      _ = (u (d.star a y) + u y) - (d.star a y + y) := by
        conv_lhs => lhs; rw [← eq]
        abel
      _ = 0 := sub_eq_zero.mpr hy
  exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_left (by norm_num))

lemma Ambient.moved (h : d.Ambient) (a : F.good) [Nontrivial (kernel F a)] :
    ∃ x, d.star a x ≠ x := by
  obtain ⟨v,hv⟩ := exists_ne (0 : kernel F a)
  obtain ⟨x,rfl⟩ := toKernel_surj F a v
  exact ⟨x,mt (h a x).mp hv⟩

end Deck
end JSP1045.Prym.Vanishing
#print axioms JSP1045.Prym.Vanishing.Deck.Ambient.detect
