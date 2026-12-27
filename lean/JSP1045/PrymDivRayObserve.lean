import JSP1045.PrymDivAxisValue
import JSP1045.PrymDivColumnSelect
import JSP1045.PrymDivTensorMark
import JSP1045.PrymArcInertia
import JSP1045.PrymNeckGrowth
import JSP1045.PrymDivBasicExists

/-! Evaluation on a positive radial path. If positive inertia is 1+P
with P²=0 then the cycle formula is simply v + z·P v. In particular
a graph vector does not require any logarithmic correction. -/
noncomputable section
set_option maxHeartbeats 270000
namespace JSP1045.Prym.Graph
open Matrix Function Filter _root_.Topology
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Groups IteratedPeriods MumfordTate.Spec
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent HodgeMetric
open Lattice.Chart FlagGeneration.CurveDetection Disk
open scoped unitInterval Matrix.Norms.Elementwise
local notation "η" => algebraMap ℚ ℂ
local notation "ρ" => algebraMap ℚ ℚ_[2]
local notation "𝓕" => 𝓝[>] (0:ℝ)
variable {n : Type} [Fintype n] [DecidableEq n]

lemma wave_linear {N P : Matrix n n ℂ} (U : GL n ℂ) (nil : IsNilpotent N) (sq : P*P = 0)
    (h : U.val * (1+P) = NormedSpace.exp (-N) * U.val) (z : ℂ) :
    wave N (-z) * U.val = U.val * (1 + z • P) := by
  have he : (NormedSpace.exp (-N) - 1) * U.val = U.val * P := by
    rw [Matrix.sub_mul,Matrix.one_mul,← h,Matrix.mul_add,Matrix.mul_one,add_sub_cancel_left]
  have sq' : (-N)^2 = 0 := by
    apply mulVec_injective
    funext x
    obtain ⟨a,rfl⟩ := msurj_gl U x
    rw [zero_mulVec,← exp_mulVec_pow_iff nil.neg,pow_two,mulVec_mulVec,Matrix.mul_assoc,
      he,← Matrix.mul_assoc,he,Matrix.mul_assoc,sq,Matrix.mul_zero,zero_mulVec]
  have ex : NormedSpace.exp (-N) = 1 + -N := by
    rw [Grid.exp_of_pow_zero ℂ sq']
    simp [Finset.sum_range_succ]
  rw [ex,add_sub_cancel_left] at he
  rw [wave,neg_smul,← smul_neg,Grid.exp_of_pow_zero ℂ (show (z • -N)^2 = 0 by
    rw [smul_pow,sq',smul_zero])]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,pow_zero,pow_one,Nat.factorial_zero,
    Nat.factorial_one,Nat.cast_one,inv_one,one_smul,zero_add,Matrix.add_mul,Matrix.one_mul,
    Matrix.smul_mul,he,Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul]

theorem squared_time : Tendsto (fun ε : ℝ => (ε : ℂ)^2) 𝓕 (𝓝[≠] (0:ℂ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · exact ((Complex.continuous_ofReal.pow 2).tendsto' (0:ℝ) 0 (by simp)).mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin] with ε h
  exact pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (show 0 < ε from h).ne')

theorem positive_index {r : ℝ} (hr : 0 < r) :
    ∃ j : ℝ → I, Tendsto j 𝓕 (𝓝[>] (0:I)) ∧ ∀ᶠ ε in 𝓕, (j ε : ℝ) * r = ε^2 := by
  let j (ε : ℝ) : I := ⟨min (ε^2 / r) 1,
    le_min (div_nonneg (sq_nonneg _) hr.le) zero_le_one,min_le_right ..⟩
  have c : Continuous j := by unfold j;fun_prop
  have h0 : j 0 = 0 := Subtype.ext (by simp [j])
  have eq : ∀ᶠ ε in 𝓕, (j ε : ℝ) * r = ε^2 := by
    have d := ((continuous_id.pow 2).div_const r).tendsto' (0:ℝ) 0 (by simp)
    filter_upwards [(d.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds zero_lt_one)] with ε h
    exact (congrArg (· * r) (min_eq_left (show ε^2 / r < 1 from h).le)).trans
      (div_mul_cancel₀ _ hr.ne')
  refine ⟨j,tendsto_nhdsWithin_iff.mpr ⟨(c.tendsto' _ _ h0).mono_left nhdsWithin_le_nhds,?_⟩,eq⟩
  filter_upwards [self_mem_nhdsWithin] with ε h
  exact show (0:ℝ) < min (ε^2/r) 1 from lt_min (div_pos (pow_pos (show 0 < ε from h) _) hr)
    zero_lt_one

variable [Current] {S T : Hall} {b : CurveInduction S} [Fintype b.ι]
    {o : Hom T b.Y.H} {x : T.Pt} {zero : o.ψ b.t = 0}
    {V : Coeff (H b) n} (R : Model b V) (a : Bank.Arc b o zero x)
    {N : Matrix n n ℂ} {C : GL n ℂ}

theorem observed (good : V.Good) (nz : o.pt x R.L.a ≠ 0)
    (P : Matrix n n ℚ) (sq : P * P = 0)
    (tr : (V.tr _ _ a.inertia).val = 1 + P.map ρ)
    (lim : FaceLimit b (o.pt x) R.localCoeff.P N C) (nil : IsNilpotent N)
    {u : n → b.Y.A} {d : b.Y.A} (v : n → ℂ)
    (pick : ∀ j c, Tendsto (fun w => axis b (o.pt x) w (u j) / axis b (o.pt x) w d)
        (𝓝[≠] 0) (𝓝 c) → v j = c)
    {j : ℝ → I} (hj : Tendsto j 𝓕 (𝓝[>] (0:I)))
    (log : ∀ᶠ ε in 𝓕, a.ray.z (j ε) = Bank.radial (ε^2))
    (f : ℝ → n → ℂ)
    (eval : ∀ᶠ ε in 𝓕, R.period (a.lift (j ε)) *ᵥ ratios b (o.pt x) u d ((ε:ℂ)^2) = f ε)
    (slow : ∀ i, Neck.Slow (fun ε => f ε i)) :
    Tendsto (fun ε : ℝ => f ε + Bank.radial (ε^2) • (P.map η *ᵥ f ε)) 𝓕
        (𝓝 ((lim.marked a.approach).val *ᵥ v)) ∧
    ((∀ᶠ ε in 𝓕, f ε ∈ V.flag (a.lift (j ε)) 1) → v ∈ standardFiltration V.grade 1) := by
  let U := GeneralLinearGroup.map η (lim.mark a.approach)
  let Q := fun ε => R.localCoeff.P (a.lift (j ε))
  let z := fun ε => -a.ray.z (j ε)
  let r (ε : ℝ) := ratios b (o.pt x) u d ((ε:ℂ)^2)
  have t : o.pt x b.t = 0 := by change x (o.ψ b.t) = 0;rw [zero,map_zero]
  have ok : ∀ᶠ ε in 𝓕, R.Valid (a.lift (j ε)) :=
    ((Sol.continuous_apply R.L.a).continuousAt.tendsto.comp (a.approach.lim.comp hj)).eventually_ne nz
  have eq : ∀ᶠ ε in 𝓕, (Q ε).val *ᵥ r ε = f ε := by
    filter_upwards [ok,eval] with ε h g
    unfold Q
    rw [R.eq_valid h,R.local_val h];exact g
  have small : Small 𝓕 (fun ε : ℝ => (ε:ℂ)^2) z (fun ε => (Q ε).val *ᵥ r ε) := by
    intro k
    apply (Neck.Slow.vector slow (-(2 * Real.pi * Complex.I : ℂ)⁻¹) k).congr'
    filter_upwards [log,eq] with ε h g
    unfold z
    have er : -(2 * Real.pi * Complex.I : ℂ)⁻¹ * (Real.log (ε^2) : ℂ) = -Bank.radial (ε^2) := by
      rw [Bank.radial,div_eq_mul_inv,neg_mul,mul_comm]
    rw [g,h,er]
  have turn := a.inertia_exp R.localCoeff (R.local_equiv good) lim nil (1+P)
    (by rw [map_plus,Matrix.map_one _ (map_zero _) (map_one _)];exact tr)
  rw [map_plus,Matrix.map_one _ (map_zero _) (map_one _)] at turn
  have sq' : P.map η * P.map η = 0 := by rw [← Matrix.map_mul,sq,Matrix.map_zero _ (map_zero _)]
  have lim' : Tendsto (fun ε => waveUnit N (z ε) * U * Q ε) 𝓕 (𝓝 C) :=
    (lim.limit a.approach).comp hj
  constructor
  · have val := dewave_column t squared_time v pick Q N U C nil lim' small
    have fin := matrix_limit (M := fun _ => U⁻¹.val) tendsto_const_nhds val
    rw [mulVec_mulVec] at fin
    refine fin.congr' ?_
    filter_upwards [eq,log] with ε e h
    rw [e,Units.val_mul,show (waveUnit N (z ε)).val = wave N (-Bank.radial (ε^2)) by
      change wave N (-a.ray.z (j ε)) = _;rw [h],wave_linear U nil sq' turn,mulVec_mulVec,
      ← Matrix.mul_assoc,Units.inv_mul,Matrix.one_mul,add_mulVec,one_mulVec,smul_mulVec]
  intro flag
  have p := Small.remove Q r small nil U C lim'
  have l := regular_column t squared_time v pick p
  have k := R.flag_limit 1 (l.comp squared_time) ok
    (by filter_upwards [eval,flag] with ε h m;rw [Function.comp_apply,h];exact m) (1 : Matrix n n ℂ)
  simpa only [one_mulVec,show (1 : Matrix n n ℂ).mulVecLin = LinearMap.id from
    LinearMap.ext fun _ => one_mulVec _,Submodule.map_id] using k

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.observed
