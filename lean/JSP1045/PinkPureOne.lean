import JSP1045.PinkPureFoot
import JSP1045.PinkGrowthMeasure

/-! Dilation with a retained, canonical short space. This is the cut
version of PinkGrowth.Flow.thicken. -/
noncomputable section
namespace JSP1045.PinkGrowth
open Module Submodule
open scoped InnerProductSpace

variable {E : Type} [LieRing E] [LieAlgebra ℝ E] [FiniteDimensional ℝ E]
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {J : E ≃ₗ[ℝ] V} (U : Flow J)
  {L : Set E} {x e : E} {C u c : ℝ}

theorem Flow.retain {Q : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {B D K : ℝ}
    (metric : MetricAt x Q) (qeq : ∀ v, Q v v = ‖J v‖^2) (hx : ‖J x‖ ≤ K)
    (hb : 0 ≤ B) (hd : 0 < D) (hc : 2 ≤ C) (bc : B ≤ C)
    (dc : 6 * D * (finrank ℝ V : ℝ)^2 ≤ C)
    (bc' : Real.exp ((B * (B * (2 * K) * K)) * Real.log 2) * 2 ≤ C)
    (hl : ∀ y ∈ L, ∀ z ∈ L, ⁅y,z⁆ ∈ L)
    (br : ∀ y z : E, ‖J ⁅y,z⁆‖ ≤ B * ‖J y‖ * ‖J z‖)
    (Γ : Submodule ℤ V) (eq : ∀ v, J v ∈ Γ ↔ v ∈ L) (n : 0 < finrank ℝ V)
    (dual : ∀ y : V, (∀ z ∈ Γ, ∃ m : ℤ, ⟪y,z⟫_ℝ = m) →
      ∃ w ∈ Γ, ‖w‖ = D * ‖y‖)
    (hu : 0 < u) (hm : ∀ w ∈ L, w ≠ 0 → u ≤ ‖J w‖)
    (thin : C * threshold C (finrank ℝ E)^2 * u < 1) :
    ∃ e : E, Axis x e (cut L (fun v => ‖J v‖) C u) ∧
      ∀ t : ℝ, ∀ v ∈ L, v ≠ 0 →
      (∀ w ∈ L, w ≠ 0 → ‖J (U.transport x e t v)‖ ≤ ‖J (U.transport x e t w)‖) →
      2 * u ≤ ‖J (U.transport x e t v)‖ := by
  have kc := (norm_nonneg _).trans hx
  have hΓ : ∀ v ∈ Γ, v ≠ 0 → u ≤ ‖v‖ := by
    intro v hv ne
    simpa using hm (J.symm v) ((eq _).mp (by simpa)) (by simpa)
  have sp : low L (fun v => ‖J v‖) (C/u) = ⊤ := by
    apply low_from_euclidean eq
    apply top_unique
    exact (span_by_duality Γ hd hu hΓ dual n).ge.trans
      (low_mono (div_le_div_of_nonneg_right dc hu.le))
  have hb' (y z : E) : ‖J ⁅y,z⁆‖ ≤ C * ‖J y‖ * ‖J z‖ :=
    (br _ _).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right bc (norm_nonneg _)) (norm_nonneg _))
  have hi := cut_abelian (by linarith : 1 ≤ C) hu (fun _ => norm_nonneg _)
    hl hb' hm sp thin
  obtain ⟨c,lc,uc,cm,_⟩ := cut_gap L (fun v => ‖J v‖) (by linarith : 1 ≤ C) hu
  obtain ⟨e,he,qe,dil⟩ := hi.direction metric
  rw [qeq,qeq] at qe
  have es : ‖J e‖ ≤ 2 * K := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hx 2]
  have sm : C * 2 * c * u < 1 := by
    have up : 2 * c ≤ threshold C (finrank ℝ E)^2 := by
      rw [sq]
      exact mul_le_mul ((hc.trans lc).trans uc) uc (by linarith) (by linarith)
    rw [mul_assoc C]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left up (by linarith)) hu.le) thin
  have ebd : B * ‖J ⁅e,x⁆‖ ≤ B * (B * (2*K) * K) :=
    mul_le_mul_of_nonneg_left ((br e x).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left es hb) hx (norm_nonneg _) (by positivity))) hb
  exact ⟨e,⟨hi,he,dil⟩,U.doubles (by linarith) hu sm (bc'.trans lc) hl br bc hm cm hi he dil ebd⟩

end JSP1045.PinkGrowth
#print axioms JSP1045.PinkGrowth.Flow.retain

end

/-! Only finitely many rational subspaces occur after moving the foot
into a compact set. In particular the integer span controlling each
stage can be fixed before choosing any point in the tube. -/
noncomputable section
namespace JSP1045.PinkGrowth
open OAI.AlgebraicGeometry.ZilberPink Pink
open OAI.NumberTheory.Transcendence Groups Matrix Set Module Metric
attribute [local instance 100] LieRing.ofAssociativeRing
open scoped Matrix.Norms.Operator

variable {G : QGrp} {ι : Type} [Fintype ι] {h : Hodge G} (A : AtHodge h)
  (b : LieFrame G ι) {K : Set (G.pts ℝ)}

theorem grid_bounded (k : IsCompact K) {R : ℝ} (p : 0 ≤ R) :
    {v : RealLie G | v ∈ b.grid ∧ ∃ g ∈ K, ‖A.J (move g v)‖ ≤ R}.Finite := by
  let f (g : G.pts ℝ) :=
    ((normMap A g).symm.trans (normMap A 1)).toLinearMap.toContinuousLinearMap
  have c : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro g
    refine continuousAt_clm_apply.mpr fun v => ?_
    let l := ((normMap A 1).toLinearMap.comp A.J.symm.toLinearMap).toContinuousLinearMap
    have t : Continuous (fun u => f u v) := by
      refine (l.continuous.comp ((move_norm_cont A (A.J.symm v)).comp continuous_inv)).congr ?_
      intro u
      change normMap A 1 (A.J.symm (A.J _)) = normMap A 1 _
      rw [A.J.symm_apply_apply]
      apply congrArg (normMap A 1)
      apply Subtype.ext
      change G.ad (u.val⁻¹)⁻¹ (A.J.symm v).val =
        G.ad (u.val⁻¹)⁻¹ (A.J.symm v).val
      rfl
    exact t.continuousAt
  obtain ⟨B,bd⟩ := k.exists_bound_of_continuousOn c.continuousOn
  let L := b.moved A (move 1)
  have l : DiscreteTopology L := by unfold L LieFrame.moved; infer_instance
  have e : DiscreteTopology L.toAddSubgroup := l
  have a : (closedBall 0 (B*R) ∩ (L.toAddSubgroup : Set (Eucl (RealLie G)))).Finite :=
    Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
      Metric.isBounded_closedBall inferInstance
  refine (a.preimage (normMap A 1).injective.injOn).subset ?_
  rintro v ⟨hv,u,hu,bv⟩
  refine ⟨mem_closedBall_zero_iff.mpr ?_,(b.mem_moved A _ _).mpr hv⟩
  have y := (f u).le_opNorm (normMap A u v)
  change ‖normMap A 1 ((normMap A u).symm (normMap A u v))‖ ≤ _ at y
  rw [LinearEquiv.symm_apply_apply] at y
  exact y.trans (mul_le_mul (bd _ hu) bv (norm_nonneg _) ((norm_nonneg _).trans (bd _ hu)))

theorem finite_axes (k : IsCompact K) {C u : ℝ} (hc : 1 ≤ C) (hu : 0 < u) :
    {W : Submodule ℝ (RealLie G) | ∃ g ∈ K,
      Narrow (b.grid : Set (RealLie G)) (fun v => ‖A.J (move g v)‖) C u W}.Finite := by
  let n := finrank ℝ (RealLie G)
  have cp : 0 < threshold C n := (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1) hc).trans_le
    (threshold_mono hc (Nat.zero_le _))
  have fs := grid_bounded A b k (mul_nonneg cp.le hu.le)
  refine (fs.powerset.image (Submodule.span ℝ)).subset ?_
  rintro W ⟨g,hg,N⟩
  refine ⟨{v | (v ∈ b.grid ∧ v ∈ W) ∧ ‖A.J (move g v)‖ ≤ threshold C (finrank ℝ W) * u},?_,
    le_antisymm (Submodule.span_le.mpr (fun _ hv => hv.1.2)) N⟩
  intro v hv
  exact ⟨hv.1.1,g,hg,hv.2.trans (mul_le_mul_of_nonneg_right
    (threshold_mono hc (Submodule.finrank_le W)) hu.le)⟩

end JSP1045.PinkGrowth
#print axioms JSP1045.PinkGrowth.grid_bounded
#print axioms JSP1045.PinkGrowth.finite_axes
