import JSP1045.PinkGrowthMeasure
import JSP1045.PinkGrowthMahler
import JSP1045.PinkGrowthAdjoint

/-! Compact representatives for the thick part, using the adjoint representation. -/
noncomputable section
namespace JSP1045.PinkGrowth
open Set Matrix OAI.AlgebraicGeometry.ZilberPink.Pink
open OAI.NumberTheory.Transcendence Groups Module
attribute [local instance 100] LieRing.ofAssociativeRing

variable {G : QGrp} {ι : Type} [Fintype ι] {h : Hodge G}
  (b : LieFrame G ι) (A : AtHodge h) {size : G.pts ℝ → ℝ}

lemma LieFrame.compare_norm : ∃ B : ℝ, 0 < B ∧
    ∀ v, ‖A.J v‖ ≤ B * ‖Complex.ofReal ∘ b.e.equivFun v‖ := by
  let P := (b.e.equivFun.symm.trans A.J).toLinearMap.toContinuousLinearMap
  obtain ⟨a,ha,pa⟩ := P.bound
  refine ⟨a,ha,fun v => ?_⟩
  have d := pa (b.e.equivFun v)
  change ‖A.J (b.e.equivFun.symm (b.e.equivFun v))‖ ≤ _ at d
  rw [b.e.equivFun.symm_apply_apply] at d
  refine d.trans (mul_le_mul_of_nonneg_left ?_ ha.le)
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  simpa only [Function.comp_apply,Complex.norm_real] using
    norm_le_pi_norm (Complex.ofReal ∘ b.e.equivFun v) i

lemma LieFrame.integer_vector (z : ι → ℤ) (nz : z ≠ 0) :
    ∃ v ∈ b.grid, v ≠ 0 ∧ Complex.ofReal ∘ b.e.equivFun v = Int.cast ∘ z := by
  let v := b.e.equivFun.symm (Int.cast ∘ z)
  have e : b.e.equivFun v = Int.cast ∘ z := b.e.equivFun.apply_symm_apply _
  refine ⟨v,(b.e.mem_span_iff_repr_mem ℤ _).mpr (fun i => ⟨z i, (congrFun e i).symm⟩),?_,?_⟩
  · intro h
    rw [h,map_zero] at e
    apply nz
    funext i
    have a : (z i : ℝ) = 0 := (congrFun e i).symm
    exact_mod_cast a
  · rw [e]
    funext i
    simp

theorem shortest_thick (p : G.AdjointReductive) (u : Shortest b A size) {τ : ℝ} (ht : 0 < τ) :
    ∃ C : Set G, IsCompact C ∧ ∀ g, τ ≤ size g → ∃ u ∈ G.pts ℤ, u * g.val ∈ C := by
  classical
  obtain ⟨B,bp,d⟩ := b.compare_norm A
  let X := {g : G.pts ℝ // τ ≤ size g}
  suffices ∃ C : Set G, IsCompact C ∧ ∀ g : X, ∃ u ∈ G.pts ℤ, u * g.val.val ∈ C by
    obtain ⟨C,k,c⟩ := this
    exact ⟨C,k,fun g hg => c ⟨g,hg⟩⟩
  apply thick_cover p b.rep (b.injective p) (show 0 < τ / B by positivity)
    (fun x : X => x.val)
  intro x z nz
  obtain ⟨v,hv,nv,e⟩ := b.integer_vector z nz
  rw [← e,b.rep_real _ ((G.pts ℝ).inv_mem x.val.property),div_le_iff₀' bp]
  exact x.property.trans (((u.2.2 x.val).2 v hv nv).trans (d _))

end JSP1045.PinkGrowth
#print axioms JSP1045.PinkGrowth.shortest_thick
