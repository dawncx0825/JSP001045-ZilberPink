import JSP1045.PrymLoopSafe
import JSP1045.PrymLoopUniform

/-! Both kinds of paths in the neck remain continuous at positive
times and also at the vanishing end. -/
noncomputable section
set_option maxHeartbeats 290000
namespace JSP1045.Prym.Near.Vary
open Filter _root_.Topology Set Metric
open scoped unitInterval
open Neck

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B] {p : C(X,ℂ)} {d : C(X,X)}
  {base : X → B} {q : ℂ × I → B} {N : Set X} {x : X} {U : Set X}

def InNeck (R : ℝ) (f : Strip (ℂ × ℂ)) : Prop :=
  ∀ᶠ r : ℝ in 𝓝[>] 0, Continuous (Function.uncurry (slice r f)) ∧
    ∀ (z : Ico 0 r × I) t, ‖slice r f z t‖ < R ∧
      (slice r f z t).1 * (slice r f z t).2 = (z.1.val:ℂ)^2

def Angular : Strip (ℂ × ℂ) := fun z s => mid z.1 (2 * Real.pi * (s:ℝ))
def Radius (R : ℝ) : Strip (ℂ × ℂ) := fun z s =>
  pt z.1 ((1 - (s:ℝ)) * z.1 + (s:ℝ) * R)

theorem angular_in {R : ℝ} (hr : 0 < R) : InNeck R Angular := by
  filter_upwards [Ioo_mem_nhdsGT hr] with r h
  refine ⟨?_,fun z t => ⟨?_,mid_time _ _⟩⟩
  · unfold Function.uncurry slice Angular mid circleMap
    fun_prop
  · unfold slice Angular
    rw [mid_norm,abs_of_nonneg z.1.2.1]
    exact z.1.2.2.trans h.2

lemma width {R : ℝ} (a : Ico 0 R) (t : I) :
    a.val ≤ (1 - (t:ℝ)) * a.val + (t:ℝ) * R ∧
    (1 - (t:ℝ)) * a.val + (t:ℝ) * R ≤ R := by
  constructor
  · nlinarith [mul_nonneg t.prop.1 (sub_nonneg.mpr a.prop.2.le)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr t.prop.2) (sub_nonneg.mpr a.prop.2.le)]

lemma quotient_bound {e x : ℝ} (h : 0 ≤ e) (hx : e ≤ x) :
    0 ≤ e^2 / x ∧ e^2 / x ≤ e := by
  have h0 := h.trans hx
  rcases h0.eq_or_lt with k|k
  · simp [← k,← h.antisymm (hx.trans k.ge)]
  exact ⟨div_nonneg (sq_nonneg _) k.le,(div_le_iff₀ k).mpr (by nlinarith)⟩

lemma quotient_cont {Y : Type} [TopologicalSpace Y] {e x : Y → ℝ}
    (he : Continuous e) (hx : Continuous x) (a : ∀ z, 0 ≤ e z) (b : ∀ z, e z ≤ x z) :
    Continuous (fun z => (e z)^2 / x z) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases h : x z = 0
  · have v := (a z).antisymm ((b z).trans h.le)
    change Tendsto _ _ (𝓝 ((e z)^2 / x z))
    rw [h,div_zero]
    have lim := he.tendsto z
    rw [← v] at lim
    exact squeeze_zero (fun y => (quotient_bound (a y) (b y)).1)
      (fun y => (quotient_bound (a y) (b y)).2) lim
  exact (he.continuousAt.pow 2).div hx.continuousAt h

theorem radius_in {R r : ℝ} (hr : 0 < r) (s : r < R) : InNeck R (Radius r) := by
  filter_upwards [Ioo_mem_nhdsGT hr] with δ h
  let f (z : (Ico 0 δ × I) × I) := z.1.1.val
  let w (z : (Ico 0 δ × I) × I) := (1 - (z.2:ℝ)) * f z + (z.2:ℝ) * r
  have hw (z) : f z ≤ w z ∧ w z ≤ r :=
    width ⟨_,z.1.1.2.1,z.1.1.2.2.trans h.2⟩ z.2
  have pos (z) : 0 ≤ f z := z.1.1.2.1
  constructor
  · have ct : Continuous (fun z => (f z)^2 / w z) :=
      quotient_cont (by unfold f;fun_prop) (by unfold w f;fun_prop) pos (fun z => (hw z).1)
    exact (Complex.continuous_ofReal.comp (show Continuous w by unfold w f;fun_prop)).prodMk
      (Complex.continuous_ofReal.comp ct)
  · intro z t
    let y := (z,t)
    change ‖((w y:ℂ),((f y ^ 2 / w y:ℝ):ℂ))‖ < R ∧
      (w y:ℂ) * ((f y ^ 2 / w y:ℝ):ℂ) = (f y:ℂ)^2
    obtain ⟨a,b⟩ := hw y
    obtain ⟨u,v⟩ := quotient_bound (pos y) a
    constructor
    · rw [Prod.norm_def,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
        abs_of_nonneg ((pos y).trans a),abs_of_nonneg u]
      exact max_lt (b.trans_lt s) ((v.trans a).trans_lt (b.trans_lt s))
    · rw [← Complex.ofReal_mul,← Complex.ofReal_pow]
      by_cases zero : w y = 0
      · rw [zero,← (pos y).antisymm (a.trans zero.le)]
        simp
      rw [mul_div_cancel₀ _ zero]

theorem BridgeChart.uniform (T : BridgeChart p base q d x)
    (hq : ∀ i, q (0,i) = q (0,0)) (o : IsOpen U) (u : x ∈ U) :
    ∃ R : ℝ, 0 < R ∧
      (∀ f, InNeck R f → Safe p base q (fun z s => T.lift z.2 (f z s))) ∧
      ∀ z : ℂ × ℂ, ‖z‖ < R → ∀ i, T.lift i z ∈ U ∧
        T.lift i z.swap = d (T.lift i z) ∧ (z.1*z.2 = 0 → T.lift i z = T.lift 0 z) := by
  obtain ⟨R,hr,H⟩ := Metric.mem_nhds_iff.mp (T.box hq o u)
  refine ⟨R,hr,?_,fun z hz i => (H (mem_ball_zero_iff.mpr hz) i).2.2.2⟩
  intro f hf
  filter_upwards [hf] with r h
  have a (z : Ico 0 r × I) (t : I) := H (mem_ball_zero_iff.mpr (h.2 z t).1) z.2
  constructor
  · apply continuous_iff_continuousAt.mpr
    intro z
    exact (a z.1 z.2).1.comp (f := fun w : (Ico 0 r × I) × I => (slice r f w.1 w.2,w.1.2))
      (h.1.prodMk (by fun_prop)).continuousAt
  · intro z t
    exact ⟨(a z t).2.1.trans (h.2 z t).2,
      (a z t).2.2.1.trans (congrArg (fun v => q (v,z.2)) (h.2 z t).2)⟩

end JSP1045.Prym.Near.Vary
#print axioms JSP1045.Prym.Near.Vary.radius_in
#print axioms JSP1045.Prym.Near.Vary.BridgeChart.uniform

namespace JSP1045.Prym.Near.Vary
open Filter _root_.Topology Set Metric
open scoped unitInterval
open Neck

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B] {p : C(X,ℂ)} {d : C(X,X)}
  {base : X → B} {q : ℂ × I → B} {N : Set X} {x : X} {U V : Set X}
  {K : LoopKit p base q d N}

lemma circle_edge (T : BridgeChart p base q d x) : Meets (circlePart T) (circlePart T) := by
  apply Eventually.of_forall
  intro ε i
  simp [circlePart,mid,circleMap_zero,neg_mul,Complex.exp_neg,Complex.exp_two_pi_mul_I]

lemma circle_origin (T : BridgeChart p base q d x) (i t : I) : circlePart T (0,i) t = x := by
  have h : mid 0 (2 * Real.pi * (t:ℝ)) = 0 :=
    norm_eq_zero.mp (by rw [mid_norm,abs_zero])
  exact (congrArg (T.lift i) h).trans (T.center i)

theorem circle_lift (hq : ∀ i, q (0,i) = q (0,0)) (o : IsOpen U) (u : x ∈ U)
    {T : BridgeChart p base q d x} {H : ℝ} (k : K.branch x T H) (h : 0 < H) :
    ∃ L : Loop p base q, L.Adapted K U V ∧
      ∀ z t, L.f (z,t) = T.lift z.2 (mid z.1.val (2 * Real.pi * (t:ℝ))) := by
  obtain ⟨R,pos,ok,_⟩ := T.uniform hq o u
  obtain ⟨L,e⟩ := make_loop (f := circlePart T) (ok Angular (angular_in pos)) (circle_edge T)
    (fun i t => (circle_origin T i t).trans (circle_origin T 0 t).symm)
  exact ⟨L,⟨_,Or.inl (.circle k h u),e⟩,e⟩

end JSP1045.Prym.Near.Vary
#print axioms JSP1045.Prym.Near.Vary.circle_lift
