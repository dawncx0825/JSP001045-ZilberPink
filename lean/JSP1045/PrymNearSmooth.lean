import JSP1045.PrymNearBand
import JSP1045.PrymDivCollar

/-! On a nearby nonzero fiber the anti-invariant classes of the cut
extend across every removed annulus. -/
noncomputable section
namespace JSP1045.Prym.Near
open Set Function Filter Topology
open OAI.NumberTheory.Transcendence Betti MumfordTate.M

variable {X : Type} [TopologicalSpace X] {p : C(X,ℂ)} {d : C(X,X)} {x : X}
    {D N : Set X} {t : ℂ}

namespace Corner
variable (c : Corner p d x) (ne : t ≠ 0)

def wrap (ne : t ≠ 0) : C(c.band t,c.band t) := by
  refine ⟨fun w => ⟨t/w.val,?_,c.div_bound t w⟩,
    (continuous_const.div continuous_subtype_val (c.nz t)).subtype_mk _⟩
  rw [norm_div,div_lt_div_iff₀ c.pos (norm_pos_iff.mpr (c.nz _ w))]
  exact mul_lt_mul_of_pos_left w.prop.2 (norm_pos_iff.mpr ne)

lemma param_wrap (ne : t ≠ 0) (w : c.band t) :
    c.param t (c.wrap ne w) = d (c.param t w) := by
  obtain ⟨-,a,b⟩ := c.chart _ (c.param_outer t w).1
  apply c.e.injOn (c.param_outer _ _).1 a
  rw [c.coord,b,c.coord]
  exact Prod.ext rfl (div_div_cancel₀ ne)

def ring (t : ℂ) : C(c.band t,fiber p t) := c.into t (fun z => c.over t z)

lemma range_ring (ne : t ≠ 0) (y : fiber p t) :
    y ∈ range (c.ring t) ↔ y.val ∈ c.outer := by
  refine (c.range_into t (Y := fiber p t) (fun w => c.over t w) (fun y => y.prop) y).trans ?_
  refine ⟨And.left,fun o => ⟨o,?_⟩⟩
  intro z
  apply ne
  rw [← show p y.val = t from y.prop,(c.chart _ o.1).1,z,zero_mul]

end Corner

def act (d : C(X,X)) (e : ∀ x, p (d x) = p x) (t : ℂ) : C(fiber p t,fiber p t) :=
  onLevel (U := {t}) d e

namespace Corners
variable (C : Corners p d D N) (hd : Involutive d) (e : ∀ x, p (d x) = p x)

abbrev B (t : ℂ) := Support.part (fiber p t) C.A
lemma act_mem (hd : Involutive d) (e : ∀ x, p (d x) = p x) (t : ℂ) :
    MapsTo (act d e t) (C.B t) (C.B t) := fun _ h => C.invariant hd h

def cutAct (hd : Involutive d) (e : ∀ x, p (d x) = p x) (t : ℂ) :=
  subMap (act d e t) (C.act_mem hd e t)

lemma ring_part (i : D) (ne : t ≠ 0) :
    (C.c i).ring t ⁻¹' C.B t = {z | (C.c i).a ≤ ‖z.val‖ ∨
      (C.c i).a ≤ ‖((C.c i).wrap ne z).val‖} := by
  ext z
  exact (C.criterion i ((C.c i).param_outer t z)).trans (by rw [Corner.coord]; rfl)

lemma ring_pull (hd : Involutive d) (e : ∀ x, p (d x) = p x) (i : D)
    (ne : t ≠ 0) (small : ‖t‖ < (C.c i).a^2)
    (x : cohom ℚ (C.B t) 1) (hx : pullH ℚ (C.cutAct hd e t) 1 x = -x) :
    pullH ℚ (subMap ((C.c i).ring t) (mapsTo_preimage _ (C.B t))) 1 x ∈
      range (pullH ℚ (subVal ((C.c i).ring t ⁻¹' C.B t)) 1) := by
  let c := C.c i
  have h : ‖t‖ / c.R < c.a := by
    rw [div_lt_iff₀ c.pos]
    exact small.trans (by rw [pow_two]; exact mul_lt_mul_of_pos_left c.lt c.positive)
  let s := c.ring t ⁻¹' C.B t
  have m : MapsTo (c.wrap ne) s s := by
    intro z hz
    change c.param t (c.wrap ne z) ∈ C.A
    rw [c.param_wrap]
    exact C.invariant hd hz
  let l := subMap (c.ring t) (mapsTo_preimage _ (C.B t))
  have sq : l.comp (subMap _ m) = (C.cutAct hd e t).comp l :=
    ContinuousMap.ext fun z => Subtype.ext (Subtype.ext (c.param_wrap ne z.val))
  refine RingBand.collar (A := c.band t) (div_pos (norm_pos_iff.mpr ne) c.pos) h c.lt rfl ne small
    (c.wrap ne) (fun _ => rfl) (C.ring_part i ne) m _ ?_
  change pullH ℚ _ 1 (pullH ℚ l 1 x) = -pullH ℚ l 1 x
  rw [← pullH_comp_apply,sq,pullH_comp_apply,hx,map_neg]

variable [T2Space X]

theorem lift_anti (hd : Involutive d) (e : ∀ x, p (d x) = p x)
    (ne : t ≠ 0) (small : ∀ i, ‖t‖ < (C.c i).a^2)
    (x : cohom ℚ (C.B t) 1) (hx : pullH ℚ (C.cutAct hd e t) 1 x = -x) :
    x ∈ range (pullH ℚ (subVal (C.B t)) 1) := by
  have := C.fin.to_subtype
  refine extends_local (Z := fun i => (C.c i).band t) (fun i => (C.c i).ring t)
    (fun i => (C.c i).open_into _ _ (fun y => y.prop)) ?_ ?_ _
    (fun i => C.ring_pull hd e i ne (small i) x hx)
  · intro i k h
    exact disjoint_left.mpr fun y a b => disjoint_left.mp (C.sep h)
      (((C.c i).range_ring ne y).mp a) (((C.c k).range_ring ne y).mp b)
  · intro y
    rcases C.cover y.val with a|⟨i,o⟩
    · exact .inl (preimage_interior_subset_interior_preimage (subVal _).continuous a)
    exact .inr ⟨i,((C.c i).range_ring ne y).mpr o⟩

end Corners
end JSP1045.Prym.Near
#print axioms JSP1045.Prym.Near.Corners.lift_anti
