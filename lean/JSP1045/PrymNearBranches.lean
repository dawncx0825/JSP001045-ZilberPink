import JSP1045.PrymNearSmooth

/-! Local charts on both punctured branches of a deleted central node.
The cut intersects each in a smaller annulus. -/
noncomputable section
namespace JSP1045.Prym.Near
open Set Function Filter Topology
open OAI.NumberTheory.Transcendence Betti MumfordTate.M

variable {X : Type} [TopologicalSpace X] {p : C(X,ℂ)} {d : C(X,X)} {x : X}
    {D N : Set X}

abbrev punct (p : C(X,ℂ)) (D : Set X) := fiber p 0 \ D

namespace Corner
variable (c : Corner p d x)

lemma annulus_zero {s : Set (c.band 0)} (hs : ∀ z : c.band 0, z ∈ s ↔ c.a ≤ ‖z.val‖) :
    Subsingleton (subH ℚ s 1) := by
  have ha := c.positive
  have e : c.band 0 = {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < c.R} := by simp [band]
  have u := RingBand.opened le_rfl ha c.lt e
  let B := {z : ℂ | c.a ≤ ‖z‖ ∧ ‖z‖ < c.R}
  have k : RingBand.Radial B c.a := by
    refine ⟨ha,fun z => norm_pos_iff.mp (ha.trans_le z.prop.1),
      fun w hw => ⟨hw.ge,hw.trans_lt c.lt⟩,?_⟩
    intro t z w hw
    change ‖w‖ ∈ Set.Ico c.a c.R
    rw [hw]
    exact (convex_Ico (𝕜 := ℝ) c.a c.R) (show c.a ∈ Set.Ico c.a c.R from ⟨le_rfl,c.lt⟩)
      (show ‖z.val‖ ∈ Set.Ico c.a c.R from z.prop)
      (sub_nonneg.mpr t.prop.2) t.prop.1 (sub_add_cancel _ _)
  let i : C(B,c.band 0) := ⟨fun z => ⟨z.val,e.ge ⟨ha.trans_le z.prop.1,z.prop.2⟩⟩,
    continuous_subtype_val.subtype_mk _⟩
  let l : C(s,B) := ⟨fun z => ⟨z.val.val,(hs z.val).mp z.prop,z.val.prop.2⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  have homeo : IsHomeomorph l := by
    refine isHomeomorph_iff_isEmbedding_surjective.mpr
      ⟨(IsEmbedding.of_comp_iff .subtypeVal).mp (show IsEmbedding
        (fun z : s => z.val.val) from (show IsEmbedding (fun z : c.band 0 => z.val)
          from IsEmbedding.subtypeVal).comp (show IsEmbedding (fun z : s => z.val) from IsEmbedding.subtypeVal)),
        fun z => ⟨⟨i z,(hs _).mpr z.prop.1⟩,rfl⟩⟩
  apply Cx.fiber.acyclic_iff.mpr
  intro n
  change Bijective (pullH ℚ (i.comp l) n)
  rw [pullH_comp]
  exact (pullH_bijective ℚ l homeo n).comp (u.restriction k i (fun _ => rfl) n)

end Corner

namespace Corners
variable (C : Corners p d D N) (hd : Involutive d) (e : ∀ x, p (d x) = p x)

lemma punct_mem (i : D) (w : (C.c i).band 0) :
    (C.c i).param 0 w ∈ punct p D := by
  let c := C.c i
  refine ⟨c.over _ _,fun m => ?_⟩
  have e := C.only i _ (c.param_outer 0 w) (C.sub m)
  have q := c.coord 0 w
  rw [e,c.zero] at q
  exact c.nz _ w (congrArg Prod.fst q.symm)

def first (i : D) : C((C.c i).band 0,punct p D) := (C.c i).into 0 (C.punct_mem i)

include C in
lemma preserves (hd : Involutive d) (e : ∀ x, p (d x) = p x) : MapsTo d (punct p D) (punct p D) := by
  intro y hy
  refine ⟨(e y).trans hy.1,fun m => ?_⟩
  have fix : d (d y) = d y := (C.c ⟨d y,m⟩).fixed
  exact hy.2 ((fix.symm.trans (hd y)) ▸ m)

def switch (hd : Involutive d) (e : ∀ x, p (d x) = p x) : C(punct p D,punct p D) :=
  subMap d (C.preserves hd e)

def side (hd : Involutive d) (e : ∀ x, p (d x) = p x) (i : D × Bool) :
    C((C.c i.1).band 0,punct p D) :=
  if i.2 then (C.switch hd e).comp (C.first i.1) else C.first i.1

include hd e

lemma side_open (i : D × Bool) : IsOpenEmbedding (C.side hd e i) := by
  have f : IsOpenEmbedding (C.first i.1) :=
    (C.c i.1).open_into 0 _ fun y => y.prop.1
  let u := C.switch hd e
  have v : Involutive u := fun y => Subtype.ext (hd y.val)
  let g : punct p D ≃ₜ punct p D := ⟨⟨u,u,v,v⟩,u.continuous,u.continuous⟩
  unfold side
  split
  · exact g.isOpenEmbedding.comp f
  · exact f

lemma side_outer (i : D × Bool) {y : punct p D} (hy : y ∈ range (C.side hd e i)) :
    y.val ∈ (C.c i.1).outer := by
  obtain ⟨w,rfl⟩ := hy
  unfold side
  split
  · exact (C.c i.1).swap_outer ((C.c i.1).param_outer _ w)
  · exact (C.c i.1).param_outer _ w

lemma opposite (i : D) :
    Disjoint (range (C.side hd e (i,false))) (range (C.side hd e (i,true))) := by
  rw [disjoint_left]
  rintro _ ⟨v,rfl⟩ ⟨w,eq⟩
  let c := C.c i
  have h : d (c.param 0 w) = c.param 0 v := congrArg Subtype.val eq
  have s := (c.chart _ (c.param_outer _ w).1).2.2
  rw [h,c.coord,c.coord,zero_div,zero_div] at s
  exact c.nz _ v (congrArg Prod.fst s)

lemma side_disjoint : Pairwise (fun i k =>
    Disjoint (range (C.side hd e i)) (range (C.side hd e k))) := by
  rintro ⟨i,b⟩ ⟨l,v⟩ ne
  by_cases h : i = l
  · subst l
    cases b <;> cases v
    · contradiction
    · exact C.opposite hd e i
    · exact (C.opposite hd e i).symm
    · contradiction
  exact disjoint_left.mpr fun _ a b => disjoint_left.mp (C.sep h)
    (C.side_outer hd e _ a) (C.side_outer hd e _ b)

lemma side_reach {i : D} (y : punct p D) (hy : y.val ∈ (C.c i).outer) :
    ∃ k, y ∈ range (C.side hd e k) := by
  let c := C.c i
  have ro (z : punct p D) : z ∈ range (C.first i) ↔ z.val ∈ c.outer ∧ (c.e z.val).1 ≠ 0 :=
    c.range_into 0 (C.punct_mem i) (fun y => y.prop.1) z
  by_cases ne : (c.e y.val).1 ≠ 0
  · exact ⟨(i,false),(ro y).mpr ⟨hy,ne⟩⟩
  have vn : (c.e y.val).2 ≠ 0 := by
    intro z
    have q := c.e.injOn hy.1 c.mem ((Prod.ext (not_not.mp ne) z).trans c.zero.symm)
    exact y.prop.2 (q.symm ▸ i.prop)
  have b : (c.e (d y.val)).1 ≠ 0 := by rw [(c.chart _ hy.1).2.2]; exact vn
  obtain ⟨w,hw⟩ := (ro (C.switch hd e y)).mpr ⟨c.swap_outer hy,b⟩
  exact ⟨(i,true),w,(congrArg (C.switch hd e) hw).trans (Subtype.ext (hd y.val))⟩

end Corners
end JSP1045.Prym.Near
#print axioms JSP1045.Prym.Near.Corners.side_reach
#print axioms JSP1045.Prym.Near.Corners.side_disjoint
#print axioms JSP1045.Prym.Near.Corner.annulus_zero
