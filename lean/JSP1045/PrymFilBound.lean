import JSP1045.PrymUniformMatch
import JSP1045.PrymLocalPair
import JSP1045.PrymLimitMark
import JSP1045.PrymDivAxisValue
import JSP1045.PrymDivRadialRay
import JSP1045.PrymNeckGrowth
import JSP1045.PrymDivRayObserve




/-! The common marked limit along a straight axis is the value
of a holomorphic matrix, with its actual rational turn. -/
noncomputable section
set_option maxHeartbeats 420000
namespace JSP1045.Prym.Lattice.Chart.Model
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix Groups
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients HodgeMetric Transport
open Filter _root_.Topology Set Disk Disk.Coordinates
open scoped unitInterval Matrix.Norms.Elementwise
local notation "η" => algebraMap ℚ ℂ
local notation "tail" => 𝓝[>] (0:I)
variable {S : Hall} {n : Type} [DecidableEq n] [Fintype n]
    {b : CurveInduction S} [Fintype b.ι] {V : Coeff (H b) n} (M : Model b V)
    {y : b.Y.Pt} {D : Coordinates b y M.L.a}
    {a : D.W → ℂ → (H b).Mark} (ha : D.Lifts a) {T : GL n ℚ}
    (h : Patch (fun w z => M.localPeriod (a w z))
      (fun w z => M.residue (D.point w z)) T (D.δ / 2))

include ha h in
private theorem patch_face (good : V.Good) (hy : y b.t = 0) (nz : y M.L.a ≠ 0) :
    ∃ C : GL n ℂ, IsNilpotent (logTurn T) ∧ FaceLimit b y M.localCoeff.P (logTurn T) C ∧
      ∀ {α : Type} {l : Filter α} {z : α → ℂ},
      Tendsto (fun i => Puiseux.q (z i)) l (𝓝 0) →
      Tendsto (fun i => waveUnit (logTurn T) (-(z i)) * M.localPeriod (a D.center (z i))) l (𝓝 C) := by
  obtain ⟨C,nil,_,f⟩ := h.limit D.center
  refine ⟨C,nil,?_,fun hz => f tendsto_const_nhds hz⟩
  intro p z k
  obtain ⟨v,t,hv⟩ := k.exact_log hy
  have cp : ∀ᶠ i in tail, ContinuousAt p i :=
    eventually_nhdsWithin_of_forall (isOpen_Ioi.continuousOn_iff.mp k.cont)
  obtain ⟨x,hx,tv,a'⟩ := D.track ha cp k.lim hy v hv
  obtain ⟨U,u⟩ := align V.toArithmeticSystem a'
  refine ⟨U,?_⟩
  have ok : ∀ᶠ i in tail, M.Valid (p i) :=
    ((Sol.continuous_apply M.L.a).continuousAt.tendsto.comp k.lim).eventually_ne nz
  apply (retime (f hx tv) t).congr'
  filter_upwards [u,ok] with i ui vi
  obtain ⟨eq,rfl⟩ := ui
  have va : M.Valid (a (x i) (v i)) := by
    have m : (H b).eval (a (x i) (v i)) = (H b).eval (p i) := congrArg Sol.toRingHom eq.symm
    unfold Valid;rw [m];exact vi
  rw [mul_assoc,M.eq_valid vi]
  exact congrArg (_ * ·) (Units.ext (M.local_shift good eq vi va))

variable {p : I → (H b).Mark} {z : I → ℂ} (k : Approach b p z y)

include ha k in
private lemma straight_shift (good : V.Good) (hy : y b.t = 0) (nz : y M.L.a ≠ 0)
    (ax : ∀ᶠ i in tail, wet b (p i) = axis b y (Puiseux.q (z i))) :
    Tendsto (fun i => Puiseux.q (z i)) tail (𝓝 0) ∧
    ∃ U : GL n ℚ, ∀ᶠ i in tail, M.localPeriod (a D.center (z i)) =
      GeneralLinearGroup.map η U * M.localCoeff.P (p i) := by
  have ty : Tendsto (fun i => (H b).eval (p i) (t b)) tail (𝓝 0) := by
    rw [← hy]
    exact ((Sol.continuous_apply b.t).tendsto y).comp k.lim
  have tq : Tendsto (fun i => Puiseux.q (z i)) tail (𝓝 0) := by
    have q := (k.ratio hy).mul ty
    rw [mul_zero] at q
    exact q.congr fun i => div_mul_cancel₀ _ (b.star.inlet.unit.map ((H b).eval (p i))).ne_zero
  have cp : ∀ᶠ i in tail, ContinuousAt p i :=
    eventually_nhdsWithin_of_forall (isOpen_Ioi.continuousOn_iff.mp k.cont)
  have cz : ∀ᶠ i in tail, ContinuousAt z i :=
    eventually_nhdsWithin_of_forall (isOpen_Ioi.continuousOn_iff.mp k.log)
  have cs : ∀ᶠ i in tail, ContinuousAt p i ∧ ContinuousAt (fun j => a D.center (z j)) i ∧
      (H b).loc (p i) = (H b).loc (a D.center (z i)) := by
    filter_upwards [cp,cz,ax,tq.eventually (axis_disk D hy),
      tq.norm.eventually (gt_mem_nhds (by simpa using D.pos : ‖(0:ℂ)‖ < D.δ))]
      with i ci zi e w sm
    exact ⟨ci,(ha.fibre D.center sm).1.comp zi,
      b.star.inj (e.trans (w.trans (ha D.center _ sm).2.symm))⟩
  obtain ⟨U,u⟩ := align V.toArithmeticSystem cs
  refine ⟨tq,U,?_⟩
  have ok : ∀ᶠ i in tail, M.Valid (p i) :=
    ((Sol.continuous_apply M.L.a).continuousAt.tendsto.comp k.lim).eventually_ne nz
  filter_upwards [u,ok] with i ui vi
  obtain ⟨eq,rfl⟩ := ui
  have va : M.Valid (a D.center (z i)) := by
    have m : (H b).eval (a D.center (z i)) = (H b).eval (p i) := congrArg Sol.toRingHom eq.symm
    unfold Valid;rw [m];exact vi
  rw [M.eq_valid vi]
  exact Units.ext (M.local_shift good eq vi va)

include k in
theorem straight_period (good : V.Good) (hy : y b.t = 0) (nz : y M.L.a ≠ 0)
    (ax : ∀ᶠ i in tail, wet b (p i) = axis b y (Puiseux.q (z i))) :
    ∃ (N : Matrix n n ℂ) (C : GL n ℂ), IsNilpotent N ∧
      ∃ (lim : FaceLimit b y M.localCoeff.P N C) (F : ℂ → Matrix n n ℂ),
      AnalyticAt ℂ F 0 ∧ ∀ᶠ i in tail, F (Puiseux.q (z i)) =
        wave N (-z i) * (lim.mark k).val.map η * M.period (p i) := by
  let D := Classical.choice (coordinates b hy nz)
  obtain ⟨a,ha⟩ := D.lift
  obtain ⟨T,h⟩ := M.patch D ha good
  obtain ⟨C,nil,lim,limit⟩ := M.patch_face ha h good hy nz
  obtain ⟨tq,U,u⟩ := M.straight_shift ha k good hy nz ax
  have eq : lim.mark k = U := by
    apply lim.unique k nil
    apply (limit tq).congr'
    filter_upwards [u] with i e
    rw [e,mul_assoc]
  obtain ⟨F,_,_,raw,hol⟩ := (h.ode D.center).extend
  have sm : ‖(0:ℂ)‖ < D.δ / 2 := by rw [norm_zero];exact half_pos D.pos
  refine ⟨_,_,nil,lim,fun w => (F w).val,hol _ sm,?_⟩
  have ok : ∀ᶠ i in tail, M.Valid (p i) :=
    ((Sol.continuous_apply M.L.a).continuousAt.tendsto.comp k.lim).eventually_ne nz
  filter_upwards [u,ok,tq.norm.eventually (gt_mem_nhds sm)] with i e hv t
  have l := raw _ t.le
  rw [eq,← M.local_val hv,← show (M.localCoeff.P (p i)).val = (M.localPeriod (p i)).val
    from congrArg Units.val (M.eq_valid hv),Matrix.mul_assoc,← show
      (M.localPeriod (a D.center (z i))).val =
      U.val.map η * (M.localCoeff.P (p i)).val from congrArg Units.val e,l,← Matrix.mul_assoc,
      ← wave_add,neg_add_cancel,wave_zero,Matrix.one_mul]

end JSP1045.Prym.Lattice.Chart.Model
#print axioms JSP1045.Prym.Lattice.Chart.Model.straight_period
end




/-! Recover the actual limit from the deformed period in a bounded
column. Meromorphicity excludes a term of size one over log time. -/
noncomputable section
set_option maxHeartbeats 250000
namespace JSP1045.Prym.Graph
open Filter Topology Matrix
local notation "𝓕" => 𝓝[>] (0 : ℝ)

private lemma inv_log :
    Tendsto (fun ε : ℝ => (Bank.radial (ε^2))⁻¹) 𝓕 (𝓝 0) ∧
      ∀ᶠ ε in 𝓕, Bank.radial (ε^2) ≠ 0 := by
  have s : Tendsto (fun ε : ℝ => ε^2) 𝓕 𝓕 := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using (show Tendsto (fun x : ℝ => x) 𝓕 (𝓝 0) from
      tendsto_id.mono_right nhdsWithin_le_nhds).pow 2,?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact sq_pos_of_pos (show 0 < x from hx)
  have h := Real.tendsto_log_nhdsGT_zero.comp s
  have t := Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_inv_atBot_zero.comp h)
  have n : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast (show (2 * Real.pi : ℝ) ≠ 0 from by positivity)) Complex.I_ne_zero
  constructor
  · simpa only [Function.comp_apply,Bank.radial,Complex.ofReal_inv,Complex.ofReal_zero,
      inv_div,div_eq_mul_inv,inv_inv,mul_zero,zero_mul,mul_comm,_root_.mul_inv_rev] using
        t.const_mul (2 * Real.pi * Complex.I : ℂ)
  filter_upwards [h.eventually (eventually_lt_atBot 0)] with ε hε
  exact div_ne_zero (Complex.ofReal_ne_zero.mpr hε.ne) n

private theorem scalar_decay (f g : ℝ → ℂ) {v : ℂ}
    (b : ∃ R : ℝ, ∀ᶠ ε in 𝓕, ‖f ε‖ ≤ R)
    (lim : Tendsto (fun ε => f ε + Bank.radial (ε^2) * g ε) 𝓕 (𝓝 v))
    (m : ∃ h : ℂ → ℂ, MeromorphicAt h 0 ∧ ∀ᶠ ε in 𝓕, g ε = h ((ε:ℂ)^2))
    (sq : Tendsto (fun ε : ℝ => (ε:ℂ)^2) 𝓕 (𝓝[≠] 0)) :
    Tendsto g 𝓕 (𝓝 0) ∧ Tendsto f 𝓕 (𝓝 v) := by
  have gg : Tendsto g 𝓕 (𝓝 0) := by
    have a := inv_log.1.mul lim
    rw [zero_mul] at a
    have e := inv_log.1.zero_mul_isBoundedUnder_le (g := f) b
    have h := a.sub e
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [inv_log.2] with ε he
    rw [mul_add,inv_mul_cancel_left₀ he,add_sub_cancel_left]
  obtain ⟨h,m,e⟩ := m
  have t : Tendsto (fun ε : ℝ => (ε:ℂ)^2 * (h ((ε:ℂ)^2) / ((ε:ℂ)^2))) 𝓕 (𝓝 0) := by
    apply gg.congr'
    filter_upwards [e,sq.eventually self_mem_nhdsWithin] with ε eq nz
    rw [eq,mul_div_cancel₀ _ (show (ε:ℂ)^2 ≠ 0 from nz)]
  obtain ⟨c,hc⟩ := no_pole (m.div analyticAt_id.meromorphicAt) sq t
  have l := (Neck.decay 1).mul (hc.comp sq)
  rw [zero_mul] at l
  have t' := l.div_const (2 * Real.pi * Complex.I : ℂ)
  rw [zero_div] at t'
  have e' : Tendsto (fun ε => Bank.radial (ε^2) * g ε) 𝓕 (𝓝 0) := by
    refine t'.congr' ?_
    filter_upwards [e,sq.eventually self_mem_nhdsWithin] with ε eq nz
    change ((ε:ℂ)^2 * _^1 * (h _ / (ε:ℂ)^2)) / _ = _
    rw [pow_one,eq,Bank.radial,mul_comm ((ε:ℂ)^2),mul_assoc,
      mul_div_cancel₀ _ (show (ε:ℂ)^2 ≠ 0 from nz),div_mul_eq_mul_div]
  have u := lim.sub e'
  rw [sub_zero] at u
  exact ⟨gg,u.congr fun _ => add_sub_cancel_right ..⟩

variable {n : Type} [Fintype n] [DecidableEq n]
theorem bounded_limit (P : Matrix n n ℂ) (f : ℝ → n → ℂ) (v : n → ℂ)
    (b : ∀ i, ∃ R : ℝ, ∀ᶠ ε in 𝓕, ‖f ε i‖ ≤ R)
    (lim : Tendsto (fun ε => f ε + Bank.radial (ε^2) • (P *ᵥ f ε)) 𝓕 (𝓝 v))
    (m : ∀ i, ∃ h : ℂ → ℂ, MeromorphicAt h 0 ∧ ∀ᶠ ε in 𝓕,
      (P *ᵥ f ε) i = h ((ε:ℂ)^2))
    (sq : Tendsto (fun ε : ℝ => (ε:ℂ)^2) 𝓕 (𝓝[≠] 0)) :
    P *ᵥ v = 0 ∧ Tendsto f 𝓕 (𝓝 v) := by
  have a (i : n) := scalar_decay (fun ε => f ε i) (fun ε => (P *ᵥ f ε) i)
    (b i) (tendsto_pi_nhds.mp lim i) (m i) sq
  have h : Tendsto f 𝓕 (𝓝 v) := tendsto_pi_nhds.mpr fun i => (a i).2
  exact ⟨tendsto_nhds_unique (matrix_limit (M := fun _ => P) tendsto_const_nhds h)
    (tendsto_pi_nhds.mpr fun i => (a i).1),h⟩

theorem row_limit (P : Matrix n n ℂ) (f : ℝ → n → ℂ) (v l : n → ℂ) (a : ℂ)
    (sqP : P * P = 0)
    (b : Tendsto (fun ε => l ⬝ᵥ f ε) 𝓕 (𝓝 a))
    (lim : Tendsto (fun ε => f ε + Bank.radial (ε^2) • (P *ᵥ f ε)) 𝓕 (𝓝 v))
    (m : ∀ i, ∃ h : ℂ → ℂ, MeromorphicAt h 0 ∧ ∀ᶠ ε in 𝓕,
      (P *ᵥ f ε) i = h ((ε:ℂ)^2))
    (sq : Tendsto (fun ε : ℝ => (ε:ℂ)^2) 𝓕 (𝓝[≠] 0)) :
    l ⬝ᵥ v = a ∧ l ⬝ᵥ (P *ᵥ v) = 0 := by
  have c : Continuous (fun x => l ⬝ᵥ x) := continuous_const.dotProduct continuous_id
  have bd : ∃ R : ℝ, ∀ᶠ ε in 𝓕, ‖l ⬝ᵥ f ε‖ ≤ R :=
    ⟨‖a‖+1,(b.norm.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ t => t.le⟩
  have val : Tendsto (fun ε => l ⬝ᵥ f ε + Bank.radial (ε^2) * (l ⬝ᵥ (P *ᵥ f ε))) 𝓕
      (𝓝 (l ⬝ᵥ v)) := by
    simpa only [Function.comp_def,dotProduct_add,dotProduct_smul,smul_eq_mul]
      using (c.tendsto _).comp lim
  choose h hm he using m
  have mer : ∃ H : ℂ → ℂ, MeromorphicAt H 0 ∧ ∀ᶠ ε in 𝓕,
      l ⬝ᵥ (P *ᵥ f ε) = H ((ε:ℂ)^2) := by
    refine ⟨fun z => ∑ i, l i * h i z,MeromorphicAt.fun_sum fun i _ =>
      analyticAt_const.meromorphicAt.mul (hm i),?_⟩
    filter_upwards [eventually_all.mpr he] with ε e
    exact Finset.sum_congr rfl (fun i _ => congrArg (l i * ·) (e i))
  have v₀ := matrix_limit (M := fun _ => P) tendsto_const_nhds lim
  simp only [mulVec_add,mulVec_smul,mulVec_mulVec,sqP,zero_mulVec,smul_zero,add_zero] at v₀
  obtain ⟨g,u⟩ := scalar_decay _ _ bd val mer sq
  exact ⟨tendsto_nhds_unique u b,tendsto_nhds_unique ((c.tendsto _).comp v₀) g⟩

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.bounded_limit
end




/-! The periods of a bounded graph column actually converge on an
axial ray. The logarithm of the limit vanishes. -/
noncomputable section
set_option maxHeartbeats 410000
namespace JSP1045.Prym.Graph
open Matrix Function Filter _root_.Topology
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Groups IteratedPeriods MumfordTate.Spec MatrixAnalytic
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent HodgeMetric
open Lattice.Chart FlagGeneration.CurveDetection Disk Disk.Coordinates
open scoped unitInterval Matrix.Norms.Elementwise
local notation "η" => algebraMap ℚ ℂ
local notation "ρ" => algebraMap ℚ ℚ_[2]
local notation "𝓕" => 𝓝[>] (0:ℝ)
variable {n : Type} [Fintype n] [DecidableEq n]

lemma first_row (P : Matrix n n ℂ) (sq : P * P = 0) (U : GL n ℂ)
    (z : ℂ) (F B : Matrix n n ℂ) (h : F = U.val * (1 + z • P) * B) :
    P * B = P * U⁻¹.val * F := by
  rw [h,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc P U⁻¹.val U.val,
    Units.inv_mul,Matrix.mul_one,Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul,sq,smul_zero,add_zero]

variable [Current] {S T : Hall} {b : CurveInduction S} [Fintype b.ι]
    {o : Hom T b.Y.H} {x : T.Pt} {zero : o.ψ b.t = 0}
    {V : Coeff (H b) n} (R : Model b V) (a : Bank.Arc b o zero x)
    {N : Matrix n n ℂ} {C : GL n ℂ}

theorem meromorphic_axis (good : V.Good) (nz : o.pt x R.L.a ≠ 0)
    (P : Matrix n n ℚ) (sq : P * P = 0)
    (tr : (V.tr _ _ a.inertia).val = 1 + P.map ρ)
    (ax : ∀ᶠ i in 𝓝[>] (0:I), wet b (a.lift i) = axis b (o.pt x) (Puiseux.q (a.ray.z i)))
    {u : n → b.Y.A} {d : b.Y.A} {v : n → ℂ}
    {j : ℝ → I} (hj : Tendsto j 𝓕 (𝓝[>] (0:I)))
    (log : ∀ᶠ ε in 𝓕, a.ray.z (j ε) = Bank.radial (ε^2))
    (f : ℝ → n → ℂ)
    (eval : ∀ᶠ ε in 𝓕, R.period (a.lift (j ε)) *ᵥ ratios b (o.pt x) u d ((ε:ℂ)^2) = f ε)
    : ∀ i, ∃ h : ℂ → ℂ, MeromorphicAt h 0 ∧ ∀ᶠ ε in 𝓕,
      (P.map η *ᵥ f ε) i = h ((ε:ℂ)^2) := by
  have t : o.pt x b.t = 0 := by change x (o.ψ b.t) = 0;rw [zero,map_zero]
  obtain ⟨N,C,nil,lim,F,hol,h⟩ := R.straight_period a.approach good t nz ax
  let U := GeneralLinearGroup.map η (lim.mark a.approach)
  have turn := a.inertia_exp R.localCoeff (R.local_equiv good) lim nil (1+P)
    (by rw [map_plus,Matrix.map_one _ (map_zero _) (map_one _)];exact tr)
  rw [map_plus,Matrix.map_one _ (map_zero _) (map_one _)] at turn
  have sq' : P.map η * P.map η = 0 := by rw [← Matrix.map_mul,sq,Matrix.map_zero _ (map_zero _)]
  let G (w : ℂ) := P.map η * U⁻¹.val * F w
  have hg : AnalyticAt ℂ G 0 := analyticAt_const.matrix_mul hol
  intro i
  refine ⟨fun w => (G w *ᵥ ratios b (o.pt x) u d w) i,?_,?_⟩
  · simp only [mulVec,dotProduct,ratios]
    apply MeromorphicAt.fun_sum
    intro k _
    exact ((analyticAt_matrix_iff.mp hg) i k).meromorphicAt.mul
      ((axis_hol t (u k)).meromorphicAt.div (axis_hol t d).meromorphicAt)
  filter_upwards [eval,hj.eventually h,log,self_mem_nhdsWithin] with ε e y l pos
  have e' : Puiseux.q (a.ray.z (j ε)) = (ε:ℂ)^2 := by
    rw [l,Bank.radial_eq (pow_pos (show 0 < ε from pos) _),Complex.ofReal_pow]
  change F _ = wave N _ * U.val * _ at y
  rw [e',wave_linear U nil sq' turn] at y
  rw [← e,mulVec_mulVec,first_row _ sq' U _ _ _ y]
end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.meromorphic_axis
end
