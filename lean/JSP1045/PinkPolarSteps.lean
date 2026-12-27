import JSP1045.PinkGrowthOrbit
import OAI.AlgebraicGeometry.ZilberPink.Pink.TransporterBounds

/-! Descend the number of doubling steps from the group to the domain.
Only a minimum over all derived lifts is used. Invariance of the systole
under point stabilizers is unnecessary. -/
noncomputable section
namespace JSP1045.PinkBridge
open OAI.AlgebraicGeometry.ZilberPink Pink Pink.PointedDomain
open OAI.NumberTheory.Transcendence Groups Matrix QGrp Hodge Analytic
open Filter Set Topology JSP1045.PinkGrowth
open scoped Matrix.Norms.Operator RealApproximation PointedDomain Plot
attribute [local instance 100] LieRing.ofAssociativeRing
variable {m : PointedDomain}

private theorem depth_on_domain (size : m.moves → ℝ) (τ : ℝ)
    (pos : ∀ g, 0 < size g) (ct : Continuous size) :
    ∃ d : m.dom → ℕ, (∀ x, ∃ N, ∀ᶠ y in 𝓝 x, d y ≤ N) ∧
      (∀ x, ∃ g : m.moves, g.val ∈ commutator m.P ∧ g • m.pt = x ∧ τ ≤ 2^(d x) * size g) ∧
      (∀ g : m.moves, g.val ∈ commutator m.P → ∀ n : ℕ, τ ≤ 2^n * size g → d (g • m.pt) ≤ n) := by
  classical
  let P (x : m.dom) (k : ℕ) := ∃ g : m.moves, g.val ∈ commutator m.P ∧
    g • m.pt = x ∧ τ ≤ 2^k * size g
  have bound (x : m.dom) : ∃ k, ∀ᶠ y in 𝓝 x, P y k := by
    obtain ⟨u,hu,e⟩ := m.spring_transitive m.pt x
    let g : m.moves := ⟨u,m.spring_moves hu⟩
    obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (τ / size g) (by norm_num : (1:ℝ) < 2)
    let v (y : m.dom) : m.moves := ⟨stride x y,m.spring_moves (m.stride_spring x y)⟩
    have h : Tendsto v (𝓝 x) (𝓝 1) := tendsto_subtype_rng.mpr (stride_tendsto x)
    have t : Tendsto (fun y => v y * g) (𝓝 x) (𝓝 g) := by
      simpa only [one_mul] using h.mul (tendsto_const_nhds (x := g))
    have l : ∀ᶠ y in 𝓝 x, τ < 2^k * size (v y * g) :=
      ((ct.tendsto g).comp t |>.const_mul ((2:ℝ)^k)).eventually
        (lt_mem_nhds ((div_lt_iff₀ (pos g)).mp hk))
    refine ⟨k,?_⟩
    filter_upwards [l,stride_act x] with y hy ey
    refine ⟨v y * g,mul_mem (m.stride_spring x y).2 hu.2,?_,hy.le⟩
    rw [mul_smul,show g • m.pt = x from e]; exact ey
  have ex (x) : ∃ k, P x k := by
    obtain ⟨k,h⟩ := bound x
    exact ⟨k,h.self_of_nhds⟩
  refine ⟨fun x => Nat.find (ex x),fun x => ?_,fun x => Nat.find_spec (ex x),?_⟩
  · obtain ⟨k,h⟩ := bound x
    exact ⟨k,h.mono fun y hy => Nat.find_min' (ex y) hy⟩
  · exact fun g hg n hn => Nat.find_min' (ex _) ⟨g,hg,rfl,hn⟩

def AffineStep (m : PointedDomain) (M : ℝ) (a : ℂ → m.dom) :=
  ∃ (H E : m.P.lie) (hH : H ∈ m.D.V) (hE : E ∈ m.D.V) (g : m.moves),
    ⁅H,E⁆ = E ∧ H - Complex.I • E ∈ (m.h m.pt).day ∧ ‖H.val‖ ≤ M ∧ ‖E.val‖ ≤ M ∧
    a = fun z => realLift hH hE g z • m.pt

theorem domain_steps (N : m.Level) {size : m.moves → ℝ} {τ M : ℝ} {K : Set m.moves}
    (pos : ∀ g, 0 < size g) (ct : Continuous size) (compact : IsCompact K)
    (core : ∀ g : m.moves, g.val ∈ commutator m.P → τ ≤ size g →
        ∃ k ∈ m.deck N, k.val ∈ commutator m.P ∧ k * g ∈ K)
    (ray : ∀ g, size g < τ →
      ∃ (h e : m.P.lie) (hh : h ∈ m.D.V) (he : e ∈ m.D.V),
        ⁅h,e⁆ = e ∧ h - Complex.I • e ∈ (m.h m.pt).day ∧ ‖h.val‖ ≤ M ∧ ‖e.val‖ ≤ M ∧
        (∀ t : ℝ, (realFlow hh t).val ∈ commutator m.P) ∧
        (∀ t : ℝ, (realFlow he t).val ∈ commutator m.P) ∧
        ∀ t : ℝ, 2 * size g ≤ size (g * (realFlow he t * realFlow hh (-Real.log 2)))) :
    ∃ (T : Set m.dom) (d : m.dom → ℕ) (a : m.dom → ℂ → m.dom),
      IsCompact T ∧ (∀ x, ∃ B, ∀ᶠ y in 𝓝 x, d y ≤ B) ∧
      (∀ y, d y = 0 → ∃ k ∈ m.Gamma N, m.act k y ∈ T) ∧
      (∀ y, d y ≠ 0 → a y 1 = y ∧ (∀ z : ℂ, -1 < z.re → HolAt (a y) z) ∧
        ∀ t : ℝ, d (a y (t * Complex.I)) < d y) ∧
      (∀ y, d y ≠ 0 → AffineStep m M (a y)) := by
  classical
  have := m.continuous_act
  obtain ⟨d,bd,r,minimal⟩ := depth_on_domain size τ pos ct
  have choose_ray (x) : ∃ a : ℂ → m.dom, d x ≠ 0 →
      (a 1 = x ∧ (∀ z : ℂ, -1 < z.re → HolAt a z) ∧
        ∀ t : ℝ, d (a (t * Complex.I)) < d x) ∧ AffineStep m M a := by
    by_cases p : d x = 0
    · exact ⟨fun _ => x,fun h => (h p).elim⟩
    obtain ⟨g,hg,eg,tg⟩ := r x
    have lt : size g < τ := by
      by_contra! e
      exact p (Nat.eq_zero_of_le_zero (eg ▸ minimal g hg 0 (by simpa using e)))
    obtain ⟨h,e,hh,he,b,u,hb,eb,dh,de,gain⟩ := ray g lt
    refine ⟨fun z => realLift hh he g z • m.pt,fun _ =>
      ⟨⟨?_,realLift_hol_open hh he b m.pt u g,?_⟩,_,_,hh,he,g,b,u,hb,eb,rfl⟩⟩
    · have o : realLift hh he g 1 = g := by
        apply Subtype.ext
        change g.val * realWord h e 1 = g.val
        norm_num [realWord,m.P.ex_zero]
      exact (congrArg (fun a : m.moves => a • m.pt) o).trans eg
    intro t
    let v := realLift hh he g (t * Complex.I)
    have ev : v = g * (realFlow he (-t / 2) * realFlow hh (-Real.log 2)) := by
      simp [v,realLift,one_div,Real.log_inv]
    have der : v.val ∈ commutator m.P := by
      rw [ev]
      exact mul_mem hg (mul_mem (de _) (dh _))
    have bound : 2 * size g ≤ size v := by rw [ev]; exact gain _
    cases w : d x with
    | zero => exact (p w).elim
    | succ n =>
      rw [w,pow_succ,mul_assoc] at tg
      exact Nat.lt_succ_of_le (minimal v der n (tg.trans
        (mul_le_mul_of_nonneg_left bound (by positivity))))
  choose a ha using choose_ray
  refine ⟨(fun g : m.moves => g • m.pt) '' K,d,a,compact.image (continuous_id.smul continuous_const),
    bd,?_,fun y ne => (ha y ne).1,fun y ne => (ha y ne).2⟩
  intro x hx
  obtain ⟨g,hg,eg,tg⟩ := r x
  rw [hx,pow_zero,one_mul] at tg
  obtain ⟨k,hk,-,r⟩ := core g hg tg
  exact ⟨_,hk,_,r,(mul_smul k g m.pt).trans (congrArg (fun z => k • z) eg)⟩

end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.domain_steps
