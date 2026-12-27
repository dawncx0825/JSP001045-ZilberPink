import JSP1045.PrymNearSides

/-! Injectivity of restriction from the finer cut. -/
noncomputable section
namespace JSP1045.Prym.Near.Corners.Refines
open Set Function Filter Topology
open OAI.NumberTheory.Transcendence Betti MumfordTate.M

variable {X : Type} [TopologicalSpace X] {p : C(X,ℂ)} {d : C(X,X)}
    {D N : Set X} {C L : Corners p d D N} {t : ℂ}
    (h : L.Refines C) (small : ∀ i, ‖t‖ < (L.c i).a^2)
    (hd : Involutive d) (e : ∀ x, p (d x) = p x)

lemma radial {b a R : ℝ} (hb : 0 < b) (l : b ≤ a) (r : a < R) :
    RingBand.Radial {z : ℂ | b ≤ ‖z‖ ∧ ‖z‖ < R} a := by
  refine ⟨hb.trans_le l,fun z => norm_pos_iff.mp (hb.trans_le z.prop.1),
    fun w hw => ⟨l.trans hw.ge,hw.trans_lt r⟩,?_⟩
  intro t z w hw
  change ‖w‖ ∈ Set.Ico b R
  rw [hw]
  exact (convex_Ico (𝕜 := ℝ) b R) (show a ∈ Set.Ico b R from ⟨l,r⟩)
    (show ‖z.val‖ ∈ Set.Ico b R from z.prop)
    (sub_nonneg.mpr t.prop.2) t.prop.1 (sub_add_cancel _ _)

include h in
lemma shell_zero (i : D) {s : Set (L.shell C i)}
    (hs : ∀ z : L.shell C i, z ∈ s ↔ (C.c i).a ≤ ‖z.val‖) :
    Subsingleton (subH ℚ s 1) := by
  let c := C.c i
  let B := {z : ℂ | c.a ≤ ‖z‖ ∧ ‖z‖ < c.R}
  have u : RingBand.Radial (L.shell C i) c.a :=
    radial (L.c i).positive (h.lt_a i).le c.lt
  have k : RingBand.Radial B c.a := radial c.positive le_rfl c.lt
  let j : C(B,L.shell C i) := ⟨fun z => ⟨z.val,(h.lt_a i).le.trans z.prop.1,z.prop.2⟩,
    continuous_subtype_val.subtype_mk _⟩
  let l : C(s,B) := ⟨fun z => ⟨z.val.val,(hs z.val).mp z.prop,z.val.prop.2⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  have homeo : IsHomeomorph l := by
    refine isHomeomorph_iff_isEmbedding_surjective.mpr
      ⟨(IsEmbedding.of_comp_iff .subtypeVal).mp (show IsEmbedding
        (fun z : s => z.val.val) from (show IsEmbedding (fun z : L.shell C i => z.val)
          from IsEmbedding.subtypeVal).comp (show IsEmbedding (fun z : s => z.val) from IsEmbedding.subtypeVal)),
        fun z => ⟨⟨j z,(hs _).mpr z.prop.1⟩,rfl⟩⟩
  apply Cx.fiber.acyclic_iff.mpr
  intro n
  change Bijective (pullH ℚ (j.comp l) n)
  rw [pullH_comp]
  exact (pullH_bijective ℚ l homeo n).comp (u.restriction k j (fun _ => rfl) n)

def P (L C : Corners p d D N) (t : ℂ) := {z : fiber L.clock t | z.val.val ∈ C.A}

include h small in
lemma first_criterion (i : D) (w : L.shell C i) :
    h.first small i w ∈ P L C t ↔ (C.c i).a ≤ ‖w.val‖ := by
  let c := C.c i
  change c.param t (h.inc small i w) ∈ C.A ↔ c.a ≤ _
  rw [C.criterion i (c.param_outer _ _),Corner.coord]
  exact or_iff_left (not_le.mpr ((lower small i w).trans (h.lt_a i)))

include h small hd e in
lemma pair_vanish (i : D × Bool) :
    Subsingleton (subH ℚ (h.side small hd e i ⁻¹' P L C t) 1) := by
  apply h.shell_zero i.1
  intro w
  refine Iff.trans ?_ (h.first_criterion small i.1 w)
  unfold side
  split
  · let y := (h.first small i.1 w).val.val
    change d y ∈ C.A ↔ y ∈ C.A
    exact ⟨fun a => hd y ▸ C.invariant hd a,fun a => C.invariant hd a⟩
  · exact Iff.rfl

def reset (L C : Corners p d D N) (t : ℂ) : C(P L C t,fiber C.clock t) :=
  ⟨fun z => ⟨⟨z.val.val.val,z.prop⟩,z.val.prop⟩,
    (((continuous_subtype_val.comp continuous_subtype_val).comp continuous_subtype_val).subtype_mk _).subtype_mk _⟩

include h small hd e in
theorem injective [T2Space X] : Injective
    (along (p := C.clock) (q := L.clock) (Support.inc h.smaller) (fun _ => rfl) t) := by
  have := C.fin.to_subtype
  have m : Injective (pullH ℚ (subVal (P L C t)) 1) := by
    refine injective_local (h.side small hd e) (h.side_open small hd e)
      (h.side_disjoint small hd e) ?_ (h.pair_vanish small hd e)
    intro y
    rcases C.cover y.val.val with a|⟨i,o⟩
    · exact .inl (preimage_interior_subset_interior_preimage
        (show Continuous (fun z : fiber L.clock t => z.val.val) from
          continuous_subtype_val.comp continuous_subtype_val) a)
    exact .inr (h.side_reach small hd e y o)
  intro x y v
  apply m
  have sq : (onLevel (U := {t}) (p := C.clock) (q := L.clock) (Support.inc h.smaller)
    (fun _ => rfl)).comp (reset L C t) = subVal (P L C t) := rfl
  rw [← sq,pullH_comp_apply,pullH_comp_apply]
  exact congrArg (pullH ℚ (reset L C t) 1) v

end JSP1045.Prym.Near.Corners.Refines
#print axioms JSP1045.Prym.Near.Corners.Refines.injective
