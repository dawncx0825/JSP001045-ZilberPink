import JSP1045.PinkGrowthForms
import JSP1045.PinkPureAmplify

/-! Projective dimensions of the concrete ratio maps used by the prime
quotient construction. -/
noncomputable section
namespace JSP1045.PinkGrowth
open OAI.AlgebraicGeometry.ZilberPink Pink PurePeriod AG
open OAI.NumberTheory.Transcendence Analytic Matrix Set Metric
open JSP1045.PinkBridge FormList

variable {s : PureDomain} {L : FlagLine s} {Γ : Subgroup s.G} {κ : Type}
variable {A : Type} {d : ℕ}

structure Charts (L : FlagLine s) (Γ : Subgroup s.G) (A : Type)
    (d : ℕ) (size : s.G → ℝ) (τ B ρ : ℝ) where
  chart : A → (Fin d → ℂ) → s.D
  key : A → L.m
  hol : ∀ a z, ‖z‖ ≤ 2 → HolAt (chart a) z
  thick : ∀ g, τ ≤ size g → ∃ (a : A) (v : Fin d → ℂ) (k : s.G),
    ‖v‖ ≤ 1 ∧ k ∈ Γ ∧ (k*g) • s.o = chart a v ∧ 1 ≤ B * ‖spark L (k*g) (key a)‖
  large : ∀ a z, ‖z‖ ≤ 2 → ∃ g : s.G,
    ρ ≤ size g ∧ g • s.o = chart a z ∧ ‖spark L g (key a)‖ ≤ B

variable {size : s.G → ℝ} {τ B ρ : ℝ}
variable [Fintype A] [Nonempty A] [Finite κ]

theorem family_dim (u : Family L Γ κ) (atlas : Charts L Γ A d size τ B ρ)
    (hb : 1 ≤ B) (hr : 0 < ρ) (pos : ∀ g, 0 < size g)
    (rays : ∀ g, size g < τ → Nonempty (Ray L size B g)) :
    dimZ (u.eval '' {x | u.g.val x ≠ 0}) ≤ d := by
  let forms : Option κ → L.formSpace Γ := fun i => Option.elim i u.g u.f
  let F (a : A) (z : Fin d → ℂ) (i : Option κ) := (forms i).val (atlas.chart a z) (atlas.key a)
  let f (g : s.G) (i : Option κ) := reading L (forms i).val g
  have read (a : A) (z : Fin d → ℂ) (g : s.G) (e : g • s.o = atlas.chart a z) :
      F a z = spark L g (atlas.key a) • f g := by
    funext i
    have b := congrFun (reading_act (L.form (forms i)) g) (atlas.key a)
    rw [e] at b
    simp only [F,f,Pi.smul_apply,smul_eq_mul]
    rw [mul_comm]
    exact b.symm
  apply descent_dim τ F f size hb hr pos
  · intro a i z hz
    exact ((((L.form (forms i)).hol _).comp
      (atlas.hol a z (by simpa using hz))).apply (atlas.key a)).analyticAt
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨g,_,rfl⟩ := s.trans s.o x
    refine ⟨g,?_,fun i => reading_ratio (L.form (u.f i)) (L.form u.g) g hx⟩
    intro zero
    have h := reading_act (L.form u.g) g
    change reading L u.g.val g = 0 at zero
    rw [zero,zero_smul] at h
    exact hx h.symm
  · intro g hg
    obtain ⟨a,v,k,hv,hk,e,b⟩ := atlas.thick g hg
    let c := spark L (k*g) (atlas.key a)
    have nz : c ≠ 0 := fun e => by
      change 1 ≤ B * ‖c‖ at b
      norm_num [e] at b
    refine ⟨a,v,c⁻¹,hv,?_,?_⟩
    · rw [norm_inv,← one_div]
      exact (div_le_iff₀ (norm_pos_iff.mpr nz)).mpr b
    · rw [read _ _ _ e, inv_smul_smul₀ nz]
      exact funext fun i => (reading_eqvt (L.form (forms i)) k hk g).symm
  · intro g hg
    obtain ⟨r⟩ := rays g hg
    refine ⟨fun z i => r.value (forms i).val z,
      funext fun i => r.start (L.form (forms i)),fun i => r.slow_value (L.form (forms i)),?_⟩
    exact fun t => ⟨_,_,r.gain t,r.boundary t,funext fun i => r.value_eq (L.form (forms i)) _⟩
  · intro a v hv
    obtain ⟨g,hg,e,b⟩ := atlas.large a v hv
    exact ⟨g,_,hg,b,read a v g e⟩

end JSP1045.PinkGrowth
#print axioms JSP1045.PinkGrowth.family_dim
