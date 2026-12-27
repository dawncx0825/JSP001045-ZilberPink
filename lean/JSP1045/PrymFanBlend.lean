import JSP1045.PrymFanLine
import JSP1045.PrymJointFan

/-! Simultaneous interpolation in the parameter ball, the logarithmic
coordinate of the puncture, and the logarithm of the additional unit. -/
noncomputable section
set_option maxHeartbeats 245000
namespace JSP1045.Prym.Fan.Line
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent
open Lattice.Chart Disk Disk.Coordinates Filter _root_.Topology Set Bank
open scoped unitInterval
variable {S : Hall} {b : CurveInduction S} [Fintype b.ι] {y : b.Y.Pt} {c : b.Y.A}
    {D : Coordinates b y c} (L K : Fan.Line D)

def basePath (s i : I) : D.W :=
  ⟨mix s (L.w i).val (K.w i).val,(convex_ball _ _)
    (L.w i).prop (K.w i).prop (sub_nonneg.mpr s.prop.2) s.prop.1 (sub_add_cancel _ _)⟩

lemma base_cont : Continuous (fun p : I × I => L.basePath K p.1 p.2) := by
  unfold basePath mix
  fun_prop

lemma small_middle (s i : I) : ‖value (middle L.u K.u s) i‖ < D.δ := by
  rcases eq_or_lt_of_le (show 0 ≤ i from i.prop.1) with rfl|hi
  · simpa [value] using D.pos
  rw [value_pos _ hi]
  apply lt_of_le_of_lt (norm_mix _ _ _)
  have a := L.small i
  have b := K.small i
  rw [value_pos _ hi] at a b
  exact max_lt a b

def blend (s : I) : Fan.Line D where
  w := ⟨L.basePath K s,(L.base_cont K).comp (continuous_const.prodMk continuous_id)⟩
  start := by
    apply Subtype.ext
    change mix s (L.w 0).val (K.w 0).val = _
    rw [L.start,K.start,mix_same]
  u := middle L.u K.u s
  cu := (middle_cont L.cu K.cu).comp (continuous_const.prodMk continuous_id).continuousOn
    (fun _ h => h)
  cv := (joint L.cu K.cu L.cv K.cv).comp (continuous_const.prodMk continuous_id)
  small := L.small_middle K s
  d := ⟨fun i => mix s (L.d i) (K.d i),by unfold mix;fun_prop⟩
  one := by change mix s (L.d 0) (K.d 0) = _;rw [L.one,K.one,mix_same]

private lemma ext_line {U V : Fan.Line D} (w : ∀ i, (U.w i).val = (V.w i).val)
    (u : ∀ i, U.u i = V.u i) (d : ∀ i, U.d i = V.d i) : U = V := by
  have h : U.w = V.w := ContinuousMap.ext fun i => Subtype.ext (w i)
  have k : U.u = V.u := funext u
  have j : U.d = V.d := ContinuousMap.ext d
  cases U;cases V
  simp only at h k j
  cases h;cases k;cases j;rfl

@[simp] lemma blend_zero : L.blend K 0 = L :=
  ext_line (fun i => mix_zero _ _) (fun i => mix_zero _ _) (fun i => mix_zero _ _)

@[simp] lemma blend_one : L.blend K 1 = K :=
  ext_line (fun i => mix_one _ _) (fun i => mix_one _ _) (fun i => mix_one _ _)

end JSP1045.Prym.Fan.Line
#print axioms JSP1045.Prym.Fan.Line.blend
