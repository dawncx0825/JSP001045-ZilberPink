import JSP1045.PrymRayTransport

/-! Transport the image of inverse inertia minus one. Only the
initial residue needs to be square-zero. The arbitrary final ray can
be at a nongeneric point of a smaller parameter family. -/
noncomputable section
set_option maxHeartbeats 250000
namespace JSP1045.Prym.Ray
open Matrix Filter _root_.Topology OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection CyclotomicConjugation
open scoped Matrix.Norms.Elementwise
local notation "K" => ℚ_[2]

variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n]

lemma scale_target {c : K} {M T N : Matrix m m K} (nil : N * N = 0)
    (sc : Scale c T M (1 + N)) :
    T * (M - 1) = c • (N * T) := by
  obtain ⟨k,hk,he⟩ := sc
  have l : Tendsto (fun i => (1 + N)^(k i) * T) atTop (𝓝 (T + c • (N * T))) := by
    refine (tendsto_const_nhds.add (hk.smul_const (N * T))).congr fun i => ?_
    rw [Inertia.power nil,Matrix.add_mul,Matrix.one_mul,Matrix.smul_mul]
  rw [Matrix.mul_sub,Matrix.mul_one,tendsto_nhds_unique he l,add_sub_cancel_left]

variable [Current] {H U : Hall} {E : Edge H.A U.A} (B : ArithmeticSystem 2 U m)
    {s t : H.Mark} (a : At (U := U) (H := H) E s) (b : At (U := U) (H := H) E t)

lemma residue_trans {N : Matrix m m K}
    (inert : (B.tr _ _ a.inertia)⁻¹.val = 1 + N) (nil : N * N = 0) :
    ∃ c : K,
      (B.tr _ _ b.inertia)⁻¹.val - 1 =
      c • ((move B s t a b (track s t)).val * N * (move B s t a b (track s t))⁻¹.val) := by
  let p := track s t
  let T := move B s t a b p
  have rev : move B t s b a p.symm = T⁻¹ := by
    have k : b.up a p.symm = (a.up b p).symm := E.up_symm a.runs b.runs p
    exact (congrArg (B.tr _ _) k).trans (B.tr_symm _ _ _)
  have e := scales (H := H) (x := H.loc t) (y := H.loc s) b a p.symm B
  rw [inert] at e
  have h := scale_target nil e
  change (move B t s b a p.symm).val * _ = _ • (N * (move B t s b a p.symm).val) at h
  rw [rev] at h
  have w := congrArg (fun M : Matrix m m K => T.val * M) h
  
  rw [← Matrix.mul_assoc,Units.mul_inv,Matrix.one_mul,Matrix.mul_smul,← Matrix.mul_assoc] at w
  exact ⟨_,w⟩

lemma fixed_residue {N : Matrix m m K}
    (inert : (B.tr _ _ a.inertia)⁻¹.val = 1 + N) (nil : N * N = 0)
    {i : Matrix m n K} {γ : Matrix n m K} (fact : N = i * γ)
    {R : Matrix m m K} (fixed : R * ((move B s t a b (track s t)).val * i) * γ =
      (move B s t a b (track s t)).val * i * γ) :
    R * ((B.tr _ _ b.inertia)⁻¹.val - 1) = (B.tr _ _ b.inertia)⁻¹.val - 1 := by
  obtain ⟨c,h⟩ := residue_trans B a b inert nil
  rw [h,fact,Matrix.mul_smul]
  congr 1
  simpa only [Matrix.mul_assoc] using
    congrArg (fun Q => Q * (move B s t a b (track s t))⁻¹.val) fixed

end JSP1045.Prym.Ray
#print axioms JSP1045.Prym.Ray.fixed_residue
