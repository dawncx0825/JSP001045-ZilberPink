import JSP1045.PinkPureMoments
import JSP1045.PinkPureNormal
import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.FlagCoordinates

/-! The projective first jet of the Poincaré sums converges at each
centre to the projective first jet of the original flag. -/

noncomputable section
namespace JSP1045.PinkBridge.Poles
open OAI.AlgebraicGeometry.ZilberPink Pink PurePeriod
open OAI.NumberTheory.Transcendence Analytic Filter Topology Matrix
open scoped Matrix.Norms.Operator AG
variable {s : PureDomain} {L : FlagLine s} {p : Peak L} {Γ : Subgroup s.G} {h : s.G}

def normAt (i : L.m) (v : L.m → ℂ) : L.m → ℂ := (v i)⁻¹ • v

private lemma hol_normAt {i : L.m} {v : L.m → ℂ} (n : v i ≠ 0) :
    HolAt (normAt (L := L) i) v :=
  ((regAt_id.apply i).inv n).smul regAt_id

lemma local_estimate (q : Control p h Γ) {n} {a : Cn n → s.D} {z} (ha : HolAt a z) :
    ∃ u : Γ → ℝ, Summable u ∧ ∀ᶠ y in 𝓝 z, ∀ k : Γ,
      ‖factor p h k (a y)‖ ^ q.m ≤ u k ∧
      ‖factor p h k (a y) ^ q.m • value p h k (a y)‖ ≤ u k := by
  obtain ⟨R,r⟩ := s.radius_plot ha
  have cont : Continuous (fun g => p.eta (h⁻¹ * g)) :=
    p.c.continuous_of_finiteDimensional.comp
      ((spark_continuous L).comp (continuous_const.mul continuous_id))
  obtain ⟨C,hC⟩ := (s.compact R).exists_bound_of_continuousOn cont.continuousOn
  refine ⟨_,(q.sum.mul_right (R^q.r)).mul_left (C^q.m),?_⟩
  filter_upwards [r] with y hy k
  let g := s.move (a y)
  have cy : ‖p.eta (h⁻¹ * g)‖ ≤ C :=
    hC g ⟨(s.norm_le_size _).trans hy, (s.norm_le_size _).trans
      ((s.size_inv g).le.trans hy)⟩
  have b {x : ℝ} (hx : 0 ≤ x) (e : x ≤ q.u k * s.size g ^ q.r) :
      ‖p.eta (h⁻¹ * g)‖ ^ q.m * x ≤ C ^ q.m * (q.u k * R ^ q.r) :=
    mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) cy _) (e.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (s.radius_nonneg _) hy _) (q.un _)))
      hx (pow_nonneg ((norm_nonneg _).trans cy) _)
  have t := q.bound le_rfl g k
  constructor
  · rw [← norm_pow,factor,div_pow,div_eq_mul_inv,norm_mul,norm_pow]
    exact b (norm_nonneg _) t.1
  rw [factor,div_pow,div_eq_mul_inv,mul_smul,norm_smul,norm_pow]
  exact b (norm_nonneg _) t.2

lemma value_line (p : Peak L) (h : s.G) (x : s.D) :
    value p h (1 : Γ) x ∈ L.line (h⁻¹ • x) ∧ value p h (1 : Γ) x ≠ 0 := by
  obtain ⟨g,-,rfl⟩ := s.trans s.o x
  rw [value_eq, Subgroup.coe_one,mul_one,← mul_smul,point]
  exact ⟨Submodule.smul_mem _ _ (spark_mem ..), smul_ne_zero (inv_ne_zero (p.eta_ne _)) (spark_ne _ _)⟩

variable [CManifold s.D]

lemma hol_value (p : Peak L) (h : s.G) (k : Γ) (x : s.D) : HolAt (value p h k) x := by
  obtain ⟨e,c⟩ := hasDim_cdim x
  rw [← e.left_inv c]
  exact (e.symm.regAt_comp_iff le_rfl (e.map_source c)).mp
    (hol_read p h (e.symm_regAt (e.map_source c)) k).1

lemma value_immersion (p : Peak L) (h : s.G) (x : s.D) {i : L.m}
    (nz : value p h (1 : Γ) x i ≠ 0) :
    HolImmersionAt (normAt (L := L) i ∘ value p h (1 : Γ)) x := by
  obtain ⟨e,c⟩ := hasDim_cdim (h⁻¹ • x)
  have mem (y) : value p 1 (1 : Γ) y ∈ L.line y := by
    simpa using (value_line (Γ := Γ) p 1 y).1
  obtain ⟨τ,hτ⟩ := FlagLine.lens_of_generator (L := L) (e.holIsoAt c)
    (hol_value p 1 (1 : Γ) _) (value_line p 1 _).2 mem
  let f := normAt (L := L) i ∘ value p h (1 : Γ)
  have a : ∀ᶠ y in 𝓝 x, τ (f y) = h⁻¹ • y ∧ HolAt τ (f y) := by
    filter_upwards [(s.hol h⁻¹ x).continuousAt.eventually hτ,
      ((hol_value p h (1 : Γ) x).apply i).continuousAt.eventually_ne nz] with y hy n
    obtain ⟨my,ny⟩ := value_line (Γ := Γ) p h y
    exact hy _ (Submodule.smul_mem _ _ my) (smul_ne_zero (inv_ne_zero n) ny)
  refine ⟨(hol_normAt (L := L) nz).comp (hol_value ..), fun t => h • τ t,
    (s.hol h _).comp a.self_of_nhds.2,?_⟩
  filter_upwards [a] with y hy
  exact (congrArg (h • ·) hy.1).trans (smul_inv_smul _ _)

lemma strict_factor (p : Peak L) (w : SummableAction Γ) (h : s.G) (k : Γ) (ne : k ≠ 1) :
    ‖factor p h k (h • s.o)‖ < 1 := by
  rw [factor_eq, inv_mul_cancel,p.eta_one,one_div,norm_inv]
  apply inv_lt_one_of_one_lt₀
  apply p.strict
  intro e
  rw [mul_smul,mul_smul,inv_smul_eq_iff] at e
  exact ne (Subtype.ext (w.free _ k.property _ e))

theorem jets (p : Peak L) (w : SummableAction Γ) (h : s.G) :
    ∃ i : L.m, ∀ᶠ d : ℕ in atTop, sum p h Γ d (h • s.o) i ≠ 0 ∧
      HolImmersionAt (normAt (L := L) i ∘ sum p h Γ d) (h • s.o) := by
  obtain ⟨q⟩ := control p h w
  obtain ⟨e,c⟩ := hasDim_cdim (h • s.o)
  let z := e (h • s.o)
  let a := e.symm
  have az : a z = h • s.o := e.left_inv c
  have ha : HolIsoAt a z := e.symm.holIsoAt (e.map_source c)
  obtain ⟨u,hu,bd⟩ := local_estimate q ha.holAt
  have hr : ∀ᶠ y in 𝓝 z, ∀ k : Γ, DifferentiableAt ℂ (factor p h k ∘ a) y ∧
      DifferentiableAt ℂ (value p h k ∘ a) y := by
    filter_upwards [ha.holAt.eventually] with y hy k
    obtain ⟨m,n⟩ := hol_read p h hy k
    exact ⟨n.analyticAt.differentiableAt,m.analyticAt.differentiableAt⟩
  have one : ∀ᶠ y in 𝓝 z, (factor p h (1 : Γ) ∘ a) y = 1 := by
    refine .of_forall fun y => ?_
    rw [Function.comp_apply,factor,Subgroup.coe_one,mul_one,div_self (p.eta_ne _)]
  have lt (k : Γ) (nk : k ≠ 1) : ‖(factor p h k ∘ a) z‖ < 1 := by
    rw [Function.comp_apply,az]
    exact strict_factor p w h k nk
  obtain ⟨val,jet,reg⟩ := normal_jets hr one lt hu bd
  obtain ⟨i,hi⟩ : ∃ i, value p h (1 : Γ) (a z) i ≠ 0 := by
    by_contra! eq
    exact (value_line (Γ := Γ) p h (a z)).2 (funext eq)
  have hi' := (value_immersion p h (a z) hi).comp ha.holImmersionAt
  let A (d : ℕ) := sum p h Γ d ∘ a
  have ev := jet_immersion (A := A)
    ((hol_value p h (1 : Γ) (a z)).comp ha.holAt) (hol_normAt hi) hi' val jet reg
  have lim : Tendsto (fun d => A d z i) atTop (𝓝 (value p h (1 : Γ) (a z) i)) :=
    (continuous_apply i).continuousAt.tendsto.comp val
  refine ⟨i,?_⟩
  rw [← az]
  filter_upwards [ev,lim.eventually_ne hi] with d hdr hne
  refine ⟨hne,ha.holImmersionAt_comp_iff.mp ?_⟩
  exact hdr

end JSP1045.PinkBridge.Poles
#print axioms JSP1045.PinkBridge.Poles.jets
