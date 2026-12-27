import JSP1045.PinkPureSeries
import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.LineRepresentation
import OAI.NumberTheory.Transcendence.Exponential.Siegel.NormalSeries

/-! A vector of scalar Poincaré series. Insert the normalized flag at
each summand. This costs a fixed number of powers of the denominator.
The proof of convergence is adapted from OpenAI/math, Pink/PeakSection
(Apache-2.0, commit 25d68c071b4859f800ddbe07a3d51f37830104d2). -/
noncomputable section
namespace JSP1045.PinkBridge.Poles
open OAI.AlgebraicGeometry.ZilberPink Pink PurePeriod
open OAI.NumberTheory.Transcendence Analytic Filter Topology Matrix
open scoped Matrix.Norms.Operator AG
variable {s : PureDomain} {L M : FlagLine s} (p : Peak L) {Γ : Subgroup s.G}
    {d : ℕ} (t : FlagLinePower L M d) (h : s.G)

def point (g : s.G) := (p.eta g)⁻¹ • spark L g

def value (k : Γ) (x : s.D) := point p (h⁻¹ * k.val * s.move x)

def factor (k : Γ) (x : s.D) := p.eta (h⁻¹ * s.move x) / p.eta (h⁻¹ * k.val * s.move x)

def sum (Γ : Subgroup s.G) (d : ℕ) (x : s.D) :=
  ∑' k : Γ, (factor p h k x)^d • value p h k x

lemma point_growth : ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧
    ∀ g, ‖point p g‖ ≤ C * ‖p.eta g‖ ^ N := by
  have f : Soft ⊤ s.size (spark L) :=
    ((Soft.self (B := s.size)).r.lamp L).mulVec (.const L.baseGenerator)
  obtain ⟨n,e⟩ := (Soft.top_iff s.two_le_size).mp f
  obtain ⟨C,N,c,b⟩ := p.growth
  refine ⟨C^n,N*n,pow_nonneg c _,fun g => ?_⟩
  rw [pow_mul, ← mul_pow, point, norm_smul, norm_inv]
  exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (p.le _))).trans
    ((e g).trans (pow_le_pow_left₀ (s.size_nonneg _) (b g) _))

structure Control (Γ : Subgroup s.G) where
  m : ℕ
  u : Γ → ℝ
  sum : Summable u
  un (k) : 0 ≤ u k
  r : ℕ
  bound {d : ℕ} : m ≤ d → ∀ g (k : Γ),
    ‖(p.eta (h⁻¹ * k.val * g)^d)⁻¹‖ ≤ u k * s.size g ^ r ∧
    ‖(p.eta (h⁻¹ * k.val * g)^d)⁻¹ • point p (h⁻¹ * k.val * g)‖ ≤ u k * s.size g ^ r

lemma control (w : SummableAction Γ) : Nonempty (Control p h Γ) := by
  obtain ⟨q⟩ := p.major w h
  obtain ⟨C,N,hC,b⟩ := point_growth p
  refine ⟨⟨q.m+N,fun k => (C+1) * q.u k,q.sum.mul_left _,fun k =>
    mul_nonneg (by positivity) (q.un k),q.r,?_⟩⟩
  intro d hd g k
  let j := h⁻¹ * k.val * g
  have small (e : ℕ) (he : q.m ≤ e) :
      (‖p.eta j‖ ^ e)⁻¹ ≤ q.u k * s.size g ^ q.r := by
    simpa only [Peak.term,one_div,norm_inv,norm_pow] using q.bound he (Peak.small_one Γ) g k
  have a := s.size_nonneg g
  constructor
  · rw [norm_inv,norm_pow]
    exact (small d (by omega)).trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (q.un k) (by linarith)) (pow_nonneg a _))
  rw [norm_smul,norm_inv,norm_pow]
  refine (mul_le_mul_of_nonneg_left (b j) (by positivity)).trans ?_
  rw [show d = d-N+N from (Nat.sub_add_cancel (by omega)).symm,pow_add]
  have nz := pow_ne_zero N (norm_ne_zero_iff.mpr (p.eta_ne j))
  calc
    _ = C * (‖p.eta j‖ ^ (d-N))⁻¹ := by
      rw [_root_.mul_inv_rev,mul_assoc,mul_left_comm,mul_comm C,inv_mul_cancel_left₀ nz,mul_comm]
    _ ≤ (C+1) * (q.u k * s.size g ^ q.r) :=
      mul_le_mul (le_add_of_nonneg_right zero_le_one) (small _ (by omega)) (by positivity) (by positivity)
    _ = _ := (mul_assoc ..).symm

lemma read {x : s.D} {v : L.m → ℂ} (l : v ∈ L.line x) (ne : v ≠ 0) (k : Γ) :
    p.c (travel L (h⁻¹ * k.val) v) ≠ 0 ∧
    value p h k x = (p.c (travel L (h⁻¹ * k.val) v))⁻¹ • travel L (h⁻¹ * k.val) v ∧
    factor p h k x = p.c (travel L h⁻¹ v) / p.c (travel L (h⁻¹ * k.val) v) := by
  obtain ⟨z,rfl⟩ := L.line_mul (spark_move ..) (spark_ne _ _) l
  have nz := (smul_ne_zero_iff.mp ne).1
  simp only [map_smul, smul_eq_mul, ← spark_mul]
  refine ⟨mul_ne_zero nz (p.eta_ne _),?_,?_⟩
  · rw [smul_smul, _root_.mul_inv_rev,mul_assoc,inv_mul_cancel₀ nz,mul_one]
    rfl
  · exact (mul_div_mul_left _ _ nz).symm

lemma hol_read {n} {a : Cn n → s.D} {z} (ha : HolAt a z) (k : Γ) :
    HolAt (value p h k ∘ a) z ∧ HolAt (factor p h k ∘ a) z := by
  obtain ⟨v,hv,l⟩ := spark_local L ha
  have e := l.mono fun y hy => read p h hy.1 hy.2 k
  have hh (g) : HolAt (fun y => travel L g (v y)) z :=
    hv.lit_clm (travel L g).toContinuousLinearMap
  have hc (g) := (hh g).lit_clm p.c.toContinuousLinearMap
  exact ⟨(((hc _).inv e.self_of_nhds.1).smul (hh _)).congr
    (e.mono fun _ hy => hy.2.1.symm), ((hc _).div (hc _) e.self_of_nhds.1).congr
    (e.mono fun _ hy => hy.2.2.symm)⟩

lemma value_eq (k : Γ) (g : s.G) :
    value p h k (g • s.o) = point p (h⁻¹ * k.val * g) := by
  rw [(read p h (spark_mem L g) (spark_ne _ _) k).2.1, ← spark_mul]
  rfl

lemma factor_eq (k : Γ) (g : s.G) :
    factor p h k (g • s.o) = p.eta (h⁻¹ * g) / p.eta (h⁻¹ * k.val * g) := by
  rw [(read p h (spark_mem L g) (spark_ne _ _) k).2.2, ← spark_mul, ← spark_mul]

def piece (i : L.m) (k : Γ) (x : s.D) :=
  value p h k x i • p.shard t h (fun _ : Γ => 1) k x

def moment (Γ : Subgroup s.G) (i : L.m) (x : s.D) :=
  ∑' k : Γ, piece p t h i k x

def raw (Γ : Subgroup s.G) (d : ℕ) (g : s.G) :=
  ∑' k : Γ, (p.eta (h⁻¹ * k.val * g)^d)⁻¹ • point p (h⁻¹ * k.val * g)

variable {p h} (q : Control p h Γ) (hd : q.m ≤ d)

include hd in
lemma raw_hasSum (g : s.G) :
    HasSum (fun k : Γ => (p.eta (h⁻¹ * k.val * g)^d)⁻¹ • point p (h⁻¹ * k.val * g))
      (raw p h Γ d g) :=
  ((q.sum.mul_right _).of_norm_bounded fun k => (q.bound hd g k).2).hasSum

lemma raw_act (k : Γ) (g : s.G) :
    raw p h Γ d (k.val * g) = raw p h Γ d g := by
  rw [raw,raw,← (Equiv.mulRight k).tsum_eq (fun l : Γ =>
    (p.eta (h⁻¹ * l.val * g)^d)⁻¹ • point p (h⁻¹ * l.val * g))]
  exact tsum_congr fun _ => by simp [mul_assoc]

lemma sum_eq (g : s.G) :
    sum p h Γ d (g • s.o) = p.eta (h⁻¹ * g)^d • raw p h Γ d g := by
  rw [sum,raw,← tsum_const_smul'']
  refine tsum_congr fun k => ?_
  rw [factor_eq,value_eq,div_pow,div_eq_mul_inv,mul_smul]


lemma piece_eq (i : L.m) (k : Γ) (g : s.G) :
    piece p t h i k (g • s.o) =
      ((p.eta (h⁻¹ * k.val * g)^d)⁻¹ • point p (h⁻¹ * k.val * g)) i • t.f (spark L g) := by
  rw [piece, value_eq, (p.by_light t h (fun _ : Γ => 1) k (spark_mem L g) (spark_ne _ _)).2,
    ← spark_mul, one_div, smul_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

include hd in
lemma moment_eq (i : L.m) (g : s.G) :
    moment p t h Γ i (g • s.o) = raw p h Γ d g i • t.f (spark L g) := by
  refine Eq.trans ?_ ((Pi.hasSum.mp (raw_hasSum q hd g) i).smul_const _).tsum_eq
  exact tsum_congr fun k => piece_eq t i k g

include hd in
lemma moment_mod (i : L.m) : s.Mod (moment p t h Γ i) := by
  have r : Soft ⊤ s.radius (fun x => raw p h Γ d (s.move x)) := by
    refine ((Soft.const (∑' k, q.u k)).mul (Soft.self.pow q.r)).of_le (.of_forall fun x => ?_)
    exact (raw_hasSum q hd _).norm_le_of_bounded (q.sum.hasSum.mul_right _)
      fun k => (q.bound hd _ k).2
  refine s.mod_iff.mpr (((r.apply i).smul (Peak.soft_lift t)).congr (.of_forall fun x => ?_))
  simpa only [s.move_o] using (moment_eq t q hd i (s.move x)).symm

include hd in
lemma moment_plot (i : L.m) {n} {a : Cn n → s.D} {z} (ha : HolAt a z) :
    HolAt (moment p t h Γ i ∘ a) z := by
  obtain ⟨N,f⟩ := (Soft.top_iff s.two_le_radius).mp (Peak.soft_lift t)
  obtain ⟨R,r⟩ := s.radius_plot ha
  suffices H : NormalSeriesAt (fun k : Γ => piece p t h i k ∘ a) z from holAt_of_analyticAt H.analyticAt
  refine ⟨_,(q.sum.mul_right (R^q.r)).mul_right (R^N),?_⟩
  filter_upwards [ha.eventually,r] with y hy ry k
  have hol : HolAt (piece p t h i k ∘ a) y := ((hol_read p h hy k).1.apply i).smul
    (p.hol_shard t h (fun _ : Γ => 1) hy k)
  refine ⟨hol.analyticAt.differentiableAt,?_⟩
  have nn := s.radius_nonneg (a y)
  rw [Function.comp_apply]
  conv_lhs => rw [← s.move_o (a y),piece_eq,norm_smul]
  exact mul_le_mul (((norm_le_pi_norm _ _).trans (q.bound hd _ k).2).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ nn ry _) (q.un k)))
    ((f _).trans (pow_le_pow_left₀ nn ry _)) (norm_nonneg _)
    (mul_nonneg (q.un k) (pow_nonneg (nn.trans ry) _))

include hd in
theorem moment_form [CManifold s.D] (i : L.m) : M.Form Γ (moment p t h Γ i) where
  mem x := by
    obtain ⟨g,-,rfl⟩ := s.trans s.o x
    rw [moment_eq t q hd]
    exact Submodule.smul_mem _ _ (t.line _ (spark_mem L g))
  hol x := by
    obtain ⟨e,c⟩ := hasDim_cdim x
    rw [← e.left_inv c]
    exact (e.symm.regAt_comp_iff le_rfl (e.map_source c)).mp
      (moment_plot t q hd i (e.symm_regAt (e.map_source c)))
  moderate := moment_mod t q hd i
  eqvt k hk x := by
    obtain ⟨g,-,rfl⟩ := s.trans s.o x
    rw [← mul_smul,moment_eq t q hd,moment_eq t q hd,
      spark_mul,travel,mulVecLin_apply,t.eqv,mulVec_smul,raw_act (p := p) (h := h) (d := d) (⟨k,hk⟩ : Γ) g]

end JSP1045.PinkBridge.Poles
#print axioms JSP1045.PinkBridge.Poles.moment_form
