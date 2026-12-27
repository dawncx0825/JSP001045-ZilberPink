import JSP1045.PrymNearTrim

/-! The region retained by a smaller cut has two half-open annular collars
inside each old coordinate chart. -/
noncomputable section
namespace JSP1045.Prym.Near
open Set Function Filter Topology
open OAI.NumberTheory.Transcendence Betti MumfordTate.M

variable {X : Type} [TopologicalSpace X] {p : C(X,ℂ)} {d : C(X,X)}
    {D N : Set X} {C L : Corners p d D N} {t : ℂ}

namespace Corners

def shell (L C : Corners p d D N) (i : D) :=
  {z : ℂ | (L.c i).a ≤ ‖z‖ ∧ ‖z‖ < (C.c i).R}

namespace Refines
variable (h : L.Refines C) (small : ∀ i, ‖t‖ < (L.c i).a^2)
include h small

lemma within (i : D) : L.shell C i ⊆ (C.c i).band t := by
  intro w hw
  refine ⟨(lt_of_lt_of_le ?_ hw.1),hw.2⟩
  rw [div_lt_iff₀ (C.c i).pos]
  apply (small i).trans
  rw [pow_two]
  exact mul_lt_mul_of_pos_left ((h.lt_a i).trans (C.c i).lt) (L.c i).positive

omit h in
lemma lower (i : D) (w : L.shell C i) : ‖t / w.val‖ < (L.c i).a := by
  rw [norm_div,div_lt_iff₀ ((L.c i).positive.trans_le w.prop.1)]
  apply (small i).trans_le
  rw [pow_two]
  exact mul_le_mul_of_nonneg_left w.prop.1 (L.c i).positive.le

def inc (h : L.Refines C) (small : ∀ i, ‖t‖ < (L.c i).a^2) (i : D) :=
  Support.inc (h.within small i)

lemma kept (i : D) (w : L.shell C i) :
    (C.c i).param t (h.inc small i w) ∈ L.A := by
  rw [h.inside i ((C.c i).param_outer _ _),Corner.coord]
  exact .inl w.prop.1

def first (h : L.Refines C) (small : ∀ i, ‖t‖ < (L.c i).a^2) (i : D) :
    C(L.shell C i,fiber L.clock t) :=
  ⟨fun w => ⟨⟨_,h.kept small i w⟩,(C.c i).over _ _⟩,
    (((C.c i).param t).continuous.comp (h.inc small i).continuous).subtype_mk _ |>.subtype_mk _⟩

lemma range_first (i : D) (y : fiber L.clock t) :
    y ∈ range (h.first small i) ↔ y.val.val ∈ (C.c i).outer ∧
      ‖((C.c i).e y.val.val).2‖ < (L.c i).a := by
  let c := C.c i
  constructor
  · rintro ⟨w,rfl⟩
    refine ⟨c.param_outer _ _,?_⟩
    change ‖(c.e (c.param t _)).2‖ < _
    rw [c.coord]
    exact lower small i w
  · rintro ⟨o,l⟩
    have a := ((h.inside i o).mp y.val.prop).resolve_right (not_le.mpr l)
    obtain ⟨w,hw⟩ := c.reach t o y.prop (norm_pos_iff.mp ((L.c i).positive.trans_le a))
    have q : (L.c i).a ≤ ‖(c.e y.val.val).1‖ := a
    rw [← hw,c.coord] at q
    exact ⟨⟨w.val,q,w.prop.2⟩,Subtype.ext (Subtype.ext hw)⟩

lemma open_first (i : D) : IsOpenEmbedding (h.first small i) := by
  let c := C.c i
  have b : IsEmbedding (h.inc small i) := (IsEmbedding.of_comp_iff .subtypeVal).mp
    (show IsEmbedding (fun w : L.shell C i => w.val) from .subtypeVal)
  refine ⟨(IsEmbedding.of_comp_iff .subtypeVal).mp ((IsEmbedding.of_comp_iff .subtypeVal).mp
    ((c.embedding t).comp b)),?_⟩
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  obtain ⟨o,l⟩ := (h.range_first small i y).mp hy
  have g : Continuous (fun z : fiber L.clock t => z.val.val) :=
    continuous_subtype_val.comp continuous_subtype_val
  have k : ContinuousAt (fun z : fiber L.clock t => ‖(c.e z.val.val).2‖) y :=
    (((c.e.continuousAt o.1).snd.comp continuousAt_subtype_val).comp continuousAt_subtype_val).norm
  filter_upwards [(c.open_outer.preimage g).mem_nhds o,
    k.eventually (gt_mem_nhds l)] with z oz lz
  exact (h.range_first small i z).mpr ⟨oz,lz⟩

end Refines
end Corners
end JSP1045.Prym.Near
#print axioms JSP1045.Prym.Near.Corners.Refines.open_first
