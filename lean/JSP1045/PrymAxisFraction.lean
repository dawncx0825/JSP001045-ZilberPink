import JSP1045.PrymAxisTaylor
import Mathlib.RingTheory.Noetherian.UniqueFactorizationDomain
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-! Specialize an arbitrary meromorphic quotient at the generic time
divisor and read it on a principal open of the center. -/
noncomputable section
set_option maxHeartbeats 310000
namespace JSP1045.Prym.Disk
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix
open OAI.AlgebraicGeometry.ZilberPink Jacobi Transport Coefficients
open Filter _root_.Topology
variable {S J : Hall} {b : CurveInduction S} [Fintype b.ι] {x : b.Y.Pt}
    {o : Hom J b.Y.H}

lemma coefficient_eq (t : x b.t = 0) (k : ℕ) (u : b.Y.A) {c : ℂ}
    (h : Tendsto (fun w => axis b x w u / w^k) (𝓝[≠] 0) (𝓝 c)) :
    x (coefficient b k u) = c := by
  induction k generalizing u c with
  | zero =>
    simp only [pow_zero,div_one] at h
    simpa only [axis_zero,coefficient] using
      tendsto_nhds_unique ((axis_hol t u).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) h
  | succ k ih =>
    have r := ih (partialTime b u) ((quotient_step (axis_hol t u) h).congr'
      (((axis_derivative t u).filter_mono nhdsWithin_le_nhds).mono fun z e => congrArg (· / z^k) e))
    change x.toRingHom (coefficient b (k+1) u) = _
    rw [coefficient,map_mul,RingHom.map_rat_algebraMap,show x.toRingHom (coefficient b k (partialTime b u)) = _ from r]
    norm_num
    exact inv_mul_cancel_left₀ (by exact_mod_cast Nat.succ_ne_zero k) c

theorem fraction_unit (z : o.ψ b.t = 0) (u : b.Y.A) (k : ℕ) (a : b.Y.A)
    (x : J.Pt) (nx : x (o.ψ a) ≠ 0) :
    (∀ᶠ w : ℂ in 𝓝[≠] 0, axis b (o.pt x) w (b.t^k*a) ≠ 0) ∧
    ∀ c : ℂ, Tendsto (fun w => axis b (o.pt x) w u / axis b (o.pt x) w (b.t^k*a))
      (𝓝[≠] 0) (𝓝 c) → x (o.ψ (coefficient b k u)) / x (o.ψ a) = c := by
  have t : o.pt x b.t = 0 := by change x (o.ψ b.t) = 0; rw [z,map_zero]
  have h : ∀ᶠ w in 𝓝 (0:ℂ), domain b (o.pt x) w :=
    (continuous_const.prodMk continuous_id).continuousAt.eventually (domain_near b _)
  have p : Tendsto (fun w => axis b (o.pt x) w a) (𝓝[≠] 0) (𝓝 (x (o.ψ a))) := by
    have m := (axis_hol t a).continuousAt.tendsto
    rw [axis_zero] at m
    exact m.mono_left nhdsWithin_le_nhds
  have eq : ∀ᶠ w in 𝓝[≠] (0:ℂ), axis b (o.pt x) w (b.t^k*a) = w^k * axis b (o.pt x) w a := by
    filter_upwards [h.filter_mono nhdsWithin_le_nhds] with w hw
    rw [map_mul,map_pow,axis_time b hw t]
  constructor
  · filter_upwards [eq,self_mem_nhdsWithin,p.eventually_ne nx] with w ew hw nw
    rw [ew];exact mul_ne_zero (pow_ne_zero _ (show w ≠ 0 from hw)) nw
  intro c l
  rw [div_eq_iff nx]
  apply coefficient_eq t k u
  apply (l.mul p).congr'
  filter_upwards [eq,p.eventually_ne nx] with w ew nw
  beta_reduce
  rw [ew,← div_div]
  exact div_mul_cancel₀ _ nw

theorem fraction (z : o.ψ b.t = 0) (ker : ∀ a, o.ψ a = 0 → b.t ∣ a)
    (u d : b.Y.A) (nd : d ≠ 0) :
    ∃ e r : J.A, e ≠ 0 ∧ ∀ x : J.Pt, x e ≠ 0 →
      (∀ᶠ w : ℂ in 𝓝[≠] 0, axis b (o.pt x) w d ≠ 0) ∧
      ∀ c : ℂ, Tendsto (fun w => axis b (o.pt x) w u / axis b (o.pt x) w d)
        (𝓝[≠] 0) (𝓝 c) → x r / x e = c := by
  have : IsNoetherianRing b.Y.A := Algebra.FiniteType.isNoetherianRing S.E _
  have n : ¬IsUnit b.t := fun h => (h.map o.ψ).ne_zero z
  obtain ⟨k,a,na,rfl⟩ := WfDvdMonoid.max_power_factor' nd n
  refine ⟨o.ψ a,o.ψ (coefficient b k u),fun e => na (ker _ e),fun x nx => ?_⟩
  exact fraction_unit (b := b) z u k a x nx

end JSP1045.Prym.Disk
#print axioms JSP1045.Prym.Disk.fraction
