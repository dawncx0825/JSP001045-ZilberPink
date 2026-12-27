import OAI.NumberTheory.Transcendence.Geo.Betti.SubExcise
import OAI.NumberTheory.Transcendence.Geo.Betti.Turn

/-! Radial deformation of annuli with any choice of boundary circles.
Interchanging the two factors of a local smoothing reverses H¹. -/
noncomputable section
set_option maxHeartbeats 130000
namespace JSP1045.Prym.RingBand
open OAI.NumberTheory.Transcendence Betti
open scoped unitInterval
open Function

variable {A B : Set ℂ} {a r R : ℝ}

structure Radial (A : Set ℂ) (a : ℝ) : Prop where
  positive : 0 < a
  nonzero : ∀ z : A, z.val ≠ 0
  circle : ∀ w : ℂ, ‖w‖ = a → w ∈ A
  segment : ∀ (t : I) (z : A) (w : ℂ), ‖w‖ = (1-t.val)*a+t.val*‖z.val‖ → w ∈ A

namespace Radial
variable (h : Radial A a)

def incl : C(A,ℂˣ) where
  toFun z := Units.mk0 z.val (h.nonzero z)
  continuous_toFun := Units.isEmbedding_val₀.continuous_iff.mpr continuous_subtype_val

def back : C(ℂˣ,A) where
  toFun z := ⟨(a / ‖(z : ℂ)‖) • (z : ℂ),h.circle _ (by
    rw [norm_smul,Real.norm_of_nonneg (div_nonneg h.positive.le (norm_nonneg _)),
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr z.ne_zero)])⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (continuous_const.div Units.continuous_val.norm
      (fun z : ℂˣ => norm_ne_zero_iff.mpr z.ne_zero)).smul Units.continuous_val

include h in
lemma homotopic (f : C(A,A)) (hf : ∀ z, (f z).val = (a / ‖z.val‖) • z.val) :
    f.Homotopic (.id _) := by
  let c := fun x : I × A => (1 - x.1.val) * (a / ‖x.2.val‖) + x.1.val
  have hc : Continuous c := by
    have n : Continuous (fun x : I × A => a / ‖x.2.val‖) :=
      continuous_const.div (continuous_subtype_val.comp continuous_snd).norm
        (fun x => norm_ne_zero_iff.mpr (h.nonzero x.2))
    unfold c
    fun_prop
  have pos (x : I × A) : 0 ≤ c x := add_nonneg
    (mul_nonneg (sub_nonneg.mpr x.1.prop.2) (div_nonneg h.positive.le (norm_nonneg _))) x.1.prop.1
  have mem (x : I × A) : c x • x.2.val ∈ A := by
    refine h.segment x.1 x.2 _ ?_
    rw [norm_smul,Real.norm_of_nonneg (pos x)]
    dsimp only [c]
    rw [add_mul,mul_assoc,div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (h.nonzero x.2))]
  let k : C(I × A,A) := ⟨fun x => ⟨_,mem x⟩,
    (hc.smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩
  refine ⟨⟨k,?_,?_⟩⟩
  · intro z
    apply Subtype.ext
    change c (0,z) • z.val = (f z).val
    simp [c,hf]
  · intro z
    apply Subtype.ext
    change c (1,z) • z.val = z.val
    simp [c]

lemma generate (n : ℤ) : Surjective (pullH ℚ h.incl n) := by
  intro x
  refine ⟨pullH ℚ h.back n x,?_⟩
  have H := h.homotopic (h.back.comp h.incl) (fun _ => rfl)
  rw [← pullH_comp_apply,pullH_eq_of_homotopic ℚ H,pullH_id,LinearMap.id_apply]

include h in
theorem restriction (k : Radial B a) (i : C(B,A)) (hi : ∀ z,(i z).val = z.val) (n : ℤ) :
    Bijective (pullH ℚ i n) := by
  let j := k.back.comp h.incl
  have left := k.homotopic (j.comp i) (by
    intro z
    change (a / ‖(i z).val‖) • (i z).val = _
    rw [hi])
  have right := h.homotopic (i.comp j) (fun z => hi (j z))
  exact pullH_bijective_of_homotopyEquiv ℚ _ ⟨i,j,left,right⟩ (fun _ => rfl) n

private lemma const_zero {X : Type} [TopologicalSpace X] (u : ℂˣ) (x : cohom ℚ ℂˣ 1) :
    (pull ℚ (ContinuousMap.const X u)).H 1 x = 0 := by
  refine loopValue_ext fun z p => ?_
  rw [loopValue_pull,map_zero]
  exact loopValue_refl u x

include h in
theorem invert {t : ℂ} (ht : t ≠ 0) (f : C(A,A))
    (hf : ∀ z, (f z).val = t / z.val) (x : cohom ℚ A 1) : pullH ℚ f 1 x = -x := by
  obtain ⟨y,rfl⟩ := h.generate 1 x
  have E : (h.incl.comp f) * h.incl = ContinuousMap.const A (Units.mk0 t ht) := by
    refine ContinuousMap.ext fun z => Units.ext ?_
    change (f z).val * z.val = t
    rw [hf,div_mul_cancel₀ _ (h.nonzero _)]
  rw [← pullH_comp_apply,eq_neg_iff_add_eq_zero,pullH_apply,pullH_apply,← pull_mul_units,E]
  exact const_zero _ _

end Radial

theorem opened (hr : 0 ≤ r) (hra : r < a) (haR : a < R)
    (he : A = {z | r < ‖z‖ ∧ ‖z‖ < R}) : Radial A a := by
  subst A
  refine ⟨hr.trans_lt hra,fun z => norm_pos_iff.mp (hr.trans_lt z.prop.1),
    fun w hw => ⟨hra.trans_eq hw.symm,hw.trans_lt haR⟩,?_⟩
  intro t z w hw
  change ‖w‖ ∈ Set.Ioo r R
  rw [hw]
  exact (convex_Ioo (𝕜 := ℝ) r R) (show a ∈ Set.Ioo r R from ⟨hra,haR⟩)
    (show ‖z.val‖ ∈ Set.Ioo r R from z.prop)
    (sub_nonneg.mpr t.prop.2) t.prop.1 (sub_add_cancel _ _)

theorem narrow (hr : 0 ≤ r) (hra : r < a) (haR : a < R)
    (he : A = {z | r < ‖z‖ ∧ ‖z‖ < R}) (hb : B = {z | a ≤ ‖z‖ ∧ ‖z‖ < R})
    (i : C(B,A)) (hi : ∀ z,(i z).val = z.val) : Bijective (pullH ℚ i 1) := by
  have ha := hr.trans_lt hra
  apply (opened hr hra haR he).restriction _ i hi
  subst B
  refine ⟨ha,fun z => norm_pos_iff.mp (ha.trans_le z.prop.1),
    fun w hw => ⟨hw.ge,hw.trans_lt haR⟩,?_⟩
  intro t z w hw
  change ‖w‖ ∈ Set.Ico a R
  rw [hw]
  exact (convex_Ico (𝕜 := ℝ) a R) (show a ∈ Set.Ico a R from ⟨le_rfl,haR⟩)
    (show ‖z.val‖ ∈ Set.Ico a R from z.prop)
    (sub_nonneg.mpr t.prop.2) t.prop.1 (sub_add_cancel _ _)

theorem exchange (hr : 0 < r) (hrR : r < R) (he : A = {z | r < ‖z‖ ∧ ‖z‖ < R})
    {t : ℂ} (ht : t ≠ 0) (f : C(A,A)) (hf : ∀ z, (f z).val = t / z.val)
    (x : cohom ℚ A 1) : pullH ℚ f 1 x = -x := by
  obtain ⟨a,ha,hb⟩ := exists_between hrR
  exact (opened hr.le ha hb he).invert ht f hf x

end JSP1045.Prym.RingBand
#print axioms JSP1045.Prym.RingBand.narrow
#print axioms JSP1045.Prym.RingBand.exchange
