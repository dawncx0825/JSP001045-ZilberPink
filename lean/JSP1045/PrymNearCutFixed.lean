import JSP1045.PrymNearComparison

/-! A class that vanishes outside the selected necks has trivial
variation. Its restriction to each neck vanishes by testing on just
one collar. Away from those necks the original restriction suffices. -/

noncomputable section
set_option maxHeartbeats 300000
namespace JSP1045.Prym.Near
open Set Function Filter Topology
open OAI.NumberTheory.Transcendence Betti MumfordTate.M

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {p : C(X,ℂ)} {d : C(X,X)} {D N : Set X} {t : ℂ}

private lemma pull_zero_of_sub {W : Type} [TopologicalSpace W]
    (f : C(Y,W)) (g : C(Z,W)) (eg : IsEmbedding g)
    (sub : ∀ y, f y ∈ range g) (x : cohom ℚ W 1) (h : pullH ℚ g 1 x = 0) :
    pullH ℚ f 1 x = 0 := by
  choose k hk using sub
  have ck : Continuous k := eg.isInducing.continuous_iff.mpr
    (show Continuous (g ∘ k) by rw [show g ∘ k = f from funext hk];exact f.continuous)
  rw [show f = g.comp ⟨k,ck⟩ from ContinuousMap.ext fun y => (hk y).symm,
    pullH_comp_apply,h,map_zero]

namespace Corners
variable (C : Corners p d D N)

lemma exterior_zero (x : H p t) (hx : C.cut t x = 0) (f : C(Y,fiber p t))
    (e : ∀ y, (f y).val ∈ C.A) : pullH ℚ f 1 x = 0 := by
  let k : C(Y,fiber C.clock t) := ⟨fun y => ⟨⟨(f y).val,e y⟩,(f y).prop⟩,by fun_prop⟩
  rw [show f = (onLevel (p := C.clock) (q := p) (U := {t}) (subVal C.A)
      (fun _ => rfl)).comp k from rfl, pullH_comp_apply]
  exact (congrArg (pullH ℚ k 1) hx).trans (map_zero _)

lemma ring_zero (x : H p t) (hx : C.cut t x = 0) (i : D) (small : ‖t‖ < (C.c i).a^2) :
    pullH ℚ ((C.c i).ring t) 1 x = 0 := by
  let c := C.c i
  have hr : ‖t‖ / c.R < c.a := by
    rw [div_lt_iff₀ c.pos]
    exact small.trans (by rw [pow_two];exact mul_lt_mul_of_pos_left c.lt c.positive)
  let U := {z : ℂ | c.a ≤ ‖z‖ ∧ ‖z‖ < c.R}
  let l : C(U,c.band t) := ⟨fun z => ⟨z.val,hr.trans_le z.prop.1,z.prop.2⟩,by fun_prop⟩
  apply (RingBand.narrow (A := c.band t) (B := U) (div_nonneg (norm_nonneg t) c.pos.le) hr c.lt rfl rfl
    l (fun _ => rfl)).1
  erw [map_zero,← pullH_comp_apply]
  apply C.exterior_zero x hx
  intro z
  change c.param t (l z) ∈ C.A
  apply (C.criterion i (c.param_outer t (l z))).mpr
  left
  change c.a ≤ ‖(c.e (c.param t (l z))).1‖
  rw [c.coord]
  exact z.prop.1

lemma outer_zero (x : H p t) (hx : C.cut t x = 0) (ne : t ≠ 0)
    (i : D) (small : ‖t‖ < (C.c i).a^2) (f : C(Y,fiber p t))
    (e : ∀ y, (f y).val ∈ (C.c i).outer) : pullH ℚ f 1 x = 0 :=
  pull_zero_of_sub f ((C.c i).ring t)
    ((C.c i).open_into _ _ (fun y => y.prop)).isEmbedding
    (fun y => ((C.c i).range_ring ne _).mpr (e y)) x (C.ring_zero x hx i small)

variable [T2Space X]

theorem cut_fixed (h : Nodal p N) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ x : H p ε, C.cut ε x = 0 → Track p ε x x := by
  have := h.finite.to_subtype
  have := C.fin.to_subtype
  obtain ⟨O,o,dj⟩ := h.finite.t2_separation
  have localize (i : N) : ∃ U : Set X, i.val ∈ U ∧ IsOpen U ∧ U ⊆ O i ∧
      (U ⊆ C.A ∨ ∃ j : D, U ⊆ (C.c j).outer) := by
    rcases C.cover i.val with e | ⟨j,m⟩
    · exact ⟨O i ∩ interior C.A,⟨(o i).1,e⟩,(o i).2.inter isOpen_interior,
        inter_subset_left,.inl (inter_subset_right.trans interior_subset)⟩
    · exact ⟨O i ∩ (C.c j).outer,⟨(o i).1,m⟩,(o i).2.inter (C.c j).open_outer,
        inter_subset_left,.inr ⟨j,inter_subset_right⟩⟩
  choose U atU op sub whereU using localize
  have dis : Pairwise (fun i k => Disjoint (range (subVal (U i))) (range (subVal (U k)))) := by
    intro i k ne
    refine (dj i.prop k.prop (fun e => ne (Subtype.ext e))).mono ?_ ?_
    · rintro _ ⟨v,rfl⟩; exact sub i v.prop
    · rintro _ ⟨v,rfl⟩; exact sub k v.prop
  obtain ⟨V,hV,test⟩ := detect_many (Z := fun i => U i) p h.proper
    (fun i => subVal (U i)) (fun i => (op i).isOpenEmbedding_subtypeVal) dis
    (fun z e avoid => h.move z e fun m => avoid ⟨z,m⟩ ⟨⟨z,atU ⟨z,m⟩⟩,rfl⟩)
  have sm : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ i, ε < (C.c i).a^2 :=
    eventually_all.mpr fun i => mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (pow_pos (C.c i).positive 2))
  filter_upwards [self_mem_nhdsWithin,small_spin hV,sm] with ε he e small
  intro x hx
  refine track_const e.1 e.2 _ (lift_of_zero _ _ (test _ e.1 2 _ fun i => ?_))
  rw [boundary_pull]
  refine (congrArg (boundary _) ?_).trans (map_zero _)
  rcases whereU i with ext | ⟨j,outer⟩
  · exact C.exterior_zero x hx _ fun y => ext y.val.prop
  · have pos : 0 < ε := he
    exact C.outer_zero x hx (Complex.ofReal_ne_zero.mpr pos.ne') j
      (by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos pos];exact small j)
      _ fun y => outer y.val.prop

end Corners
end JSP1045.Prym.Near
#print axioms JSP1045.Prym.Near.Corners.cut_fixed
