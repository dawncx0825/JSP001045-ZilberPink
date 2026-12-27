import JSP1045.PinkGrowthFlow
import JSP1045.PinkGrowthTransfer

/-! The whole real translate of a suitable point doubles the systole.
Only the infinitesimal adjoint flow and the Hodge metric at the initial point
enter the proof. -/
noncomputable section
namespace JSP1045.PinkGrowth
open Module Submodule
open scoped InnerProductSpace

variable {E : Type} [LieRing E] [LieAlgebra ℝ E] [FiniteDimensional ℝ E]
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {J : E ≃ₗ[ℝ] V} (U : Flow J)
  {L : Set E} {x e : E} {C u c : ℝ}

def Flow.transport (x e : E) (t : ℝ) : E ≃ₗ⁅ℝ⁆ E :=
  (U.run e t).trans (U.run ⁅e,x⁆ (Real.log 2))

theorem Flow.doubles {B H : ℝ} {W : Submodule ℝ E}
    (hc : 1 ≤ C) (hu : 0 < u)
    (small : C * 2 * c * u < 1) (large : Real.exp (H * Real.log 2) * 2 ≤ c)
    (hl : ∀ y ∈ L, ∀ z ∈ L, ⁅y,z⁆ ∈ L)
    (hb : ∀ y z : E, ‖J ⁅y,z⁆‖ ≤ B * ‖J y‖ * ‖J z‖) (bc : B ≤ C)
    (hm : ∀ w ∈ L, w ≠ 0 → u ≤ ‖J w‖)
    (hw : W = low L (fun v => ‖J v‖) (c * u))
    (hi : InnerAbelian W) (he : e ∈ W) (hd : ∀ w ∈ W, ⁅⁅e,x⁆,w⁆ = w)
    (bd : B * ‖J ⁅e,x⁆‖ ≤ H)
    (t : ℝ) (v : E) (hv : v ∈ L) (ne : v ≠ 0)
    (m : ∀ w ∈ L, w ≠ 0 → ‖J (U.transport x e t v)‖ ≤ ‖J (U.transport x e t w)‖) :
    2 * u ≤ ‖J (U.transport x e t v)‖ := by
  subst W
  have pb : 0 < ‖J (U.transport x e t v)‖ := norm_pos_iff.mpr (by simpa using ne)
  refine gain (q := fun w => ‖J (U.transport x e t w)‖) (zero_le_one.trans hc)
    (by norm_num : (0 : ℝ) < 2) (Real.exp_pos _) hu large small hl ?_ hm hv ne pb m ?_ he ?_
  · intro y z
    rw [LieEquiv.map_lie]
    exact (hb _ _).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right bc (norm_nonneg _)) (norm_nonneg _))
  · intro w hw
    have d : U.run ⁅e,x⁆ (Real.log 2) w = (2:ℝ) • w := by
      simpa only [one_mul,Real.exp_log (show (0:ℝ) < 2 by norm_num)] using U.scale (h := ⁅e,x⁆) (w := w) (a := 1) (by rw [one_smul,hd w hw]) (Real.log 2)
    change ‖J (U.run ⁅e,x⁆ (Real.log 2) (U.run e t w))‖ = _
    rw [U.stationary (hi.1 e he w hw),d,map_smul,norm_smul,Real.norm_of_nonneg (by norm_num)]
  · intro w h
    change ‖J w‖ ≤ _ * ‖J (U.run ⁅e,x⁆ (Real.log 2) (U.run e t w))‖
    rw [U.stationary h]
    exact U.lower (Real.log_nonneg (by norm_num)) _ _ fun y =>
      (hb _ _).trans (mul_le_mul_of_nonneg_right bd (norm_nonneg _))

lemma low_from_euclidean {Γ : Submodule ℤ V} {r : ℝ}
    (eq : ∀ x, J x ∈ Γ ↔ x ∈ L) (sp : low (Γ : Set V) (‖·‖) r = ⊤) :
    low L (fun v => ‖J v‖) r = ⊤ := by
  have t : J.toLinearMap '' {v | v ∈ L ∧ ‖J v‖ ≤ r} = {v | v ∈ Γ ∧ ‖v‖ ≤ r} := by
    ext v
    constructor
    · rintro ⟨w,⟨hw,hb⟩,rfl⟩
      exact ⟨(eq w).mpr hw,hb⟩
    · rintro ⟨hv,hb⟩
      exact ⟨J.symm v,⟨(eq _).mp (by simpa),by simpa⟩,J.apply_symm_apply v⟩
  apply Submodule.map_injective_of_injective J.injective
  rw [low,Submodule.map_span,t,Submodule.map_top,LinearMap.range_eq_top.mpr J.surjective]
  exact sp

theorem Flow.thicken {Q : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {B D K : ℝ}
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
    ∃ e : E, ‖J e‖ ≤ 2 * K ∧ ⁅⁅e,x⁆,e⁆ = e ∧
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
  obtain ⟨c,lc,uc,hi⟩ := short_space (by linarith : 1 ≤ C) hu (fun _ => norm_nonneg _)
    hl hb' hm sp thin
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
  exact ⟨e,es,dil _ he,U.doubles (by linarith) hu sm (bc'.trans lc) hl br bc hm rfl hi he dil ebd⟩

end JSP1045.PinkGrowth
#print axioms JSP1045.PinkGrowth.Flow.thicken
