import JSP1045.PrymNearSelection

/-! The germ of the moving time section is determined by its trace.
All regularity conclusions hold for any extension of that germ. -/
noncomputable section
namespace JSP1045.Prym.Near
open Set Filter Topology Metric Function
open scoped unitInterval

variable {X S B : Type} [TopologicalSpace X] [TopologicalSpace S] [TopologicalSpace B]
    {a : S → B} {t : S → ℂ} {p : X → S} {d : X → X} {x : X}
    {J R : Ribbon a t} {O : Set X}

lemma Ribbon.axis_same (h : ∀ i, J.j (i,0) = R.j (i,0)) (i) : J.q i = R.q i :=
  (J.axis (i,0)).symm.trans ((congrArg a (h i)).trans (R.axis (i,0)))

lemma Ribbon.same (h : ∀ i, J.j (i,0) = R.j (i,0)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i z, ‖z‖ < δ → J.j (i,z) = R.j (i,z) := by
  let G := {w | J.j w = R.j w}
  have g (i : I) : (i,0) ∈ interior G := by
    apply mem_interior_iff_mem_nhds.mpr
    have n := J.left i
    rw [h i] at n
    filter_upwards [(R.j.continuous.tendsto (i,0)).eventually n,
      (continuous_snd.tendsto (i,(0 : ℂ))) (ball_mem_nhds _ R.pos)] with w l m
    have q : a (R.j w) = J.q w.1 := (R.axis w).trans (axis_same h w.1).symm
    have e := l _ q
    rw [R.right w (mem_ball_zero_iff.mp m)] at e
    exact e
  have z : (0:ℂ) ∈ (Prod.snd '' (interior G)ᶜ)ᶜ := by
    rintro ⟨⟨i,z⟩,n,eq⟩
    change z = 0 at eq
    exact n (eq.symm ▸ g i)
  obtain ⟨δ,pos,m⟩ := Metric.mem_nhds_iff.mp
    ((isClosedMap_snd_of_compactSpace _ isOpen_interior.isClosed_compl).isOpen_compl.mem_nhds z)
  exact ⟨δ,pos,fun i w hw => interior_subset (s := G) (a := (i,w))
    (Classical.byContradiction fun n => m (mem_ball_zero_iff.mpr hw) ⟨(i,w),n,rfl⟩)⟩

def Window.change (V : Window p d J x) (h : ∀ i, J.j (i,0) = R.j (i,0))
    {δ : ℝ} (pos : 0 < δ) (eq : ∀ i z, ‖z‖ < δ → J.j (i,z) = R.j (i,z)) :
    Window p d R x := by
  let r := min V.R (Real.sqrt (min δ R.δ))
  have l : r ≤ V.R := min_le_left .. 
  have pr : 0 < r := lt_min V.pos (Real.sqrt_pos.mpr (lt_min pos R.pos))
  have bd : r^2 ≤ min δ R.δ :=
    (pow_le_pow_left₀ pr.le (min_le_right ..) 2).trans_eq (Real.sq_sqrt (le_min pos.le R.pos.le))
  refine ⟨V.c,r,pr,bd.trans (min_le_right ..),V.V,V.compact,
    fun i => (Ribbon.axis_same h i) ▸ V.near i,
    (Set.prod_mono Subset.rfl (ball_subset_ball l)).trans V.room,?_⟩
  intro i w hw
  rw [← Ribbon.axis_same h i,V.level i w (ball_subset_ball l hw)]
  apply eq
  have a : max ‖w.1‖ ‖w.2‖ < r := mem_ball_zero_iff.mp hw
  rw [norm_mul]
  apply lt_of_lt_of_le _ (bd.trans (min_le_left ..))
  rw [pow_two]
  exact (mul_le_mul_of_nonneg_right (max_lt_iff.mp a).1.le (norm_nonneg _)).trans_lt
    (mul_lt_mul_of_pos_left (max_lt_iff.mp a).2 pr)

theorem Windows.Deletes.change {W : Windows p d J} (del : W.Deletes O)
    (h : ∀ i, J.j (i,0) = R.j (i,0)) :
    ∃ V : Windows p d R, V.Deletes O := by
  obtain ⟨δ,pos,eq⟩ := Ribbon.same h
  exact ⟨⟨W.ι,W.fin,W.x,fun i => (W.w i).change h pos eq,W.sep⟩,
    fun i z k => del i z (k.trans (h i).symm)⟩

end JSP1045.Prym.Near
#print axioms JSP1045.Prym.Near.Windows.Deletes.change
