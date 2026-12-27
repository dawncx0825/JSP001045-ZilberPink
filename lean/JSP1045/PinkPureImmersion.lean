import JSP1045.PinkPureJets

/-! Ratios of finitely many moderate scalar forms of the same weight
give local holomorphic immersions on the arithmetic quotient of a prime
domain. The weight threshold may depend on the centre. -/

noncomputable section
namespace JSP1045.PinkBridge
open OAI.AlgebraicGeometry.ZilberPink Pink PurePeriod
open OAI.NumberTheory.Transcendence Analytic Filter Topology Matrix
open Poles

open scoped Classical in
/-- The proportionality coefficient of two vectors, set to zero if the
denominator vanishes or the vectors are not proportional. -/
def ratio {I : Type} (v w : I → ℂ) : ℂ :=
  if h : w ≠ 0 ∧ ∃ c : ℂ, c • w = v then h.2.choose else 0

lemma ratio_eq {I : Type} {v w : I → ℂ} {c : ℂ} (n : w ≠ 0) (e : c • w = v) :
    ratio v w = c := by
  have h : w ≠ 0 ∧ ∃ a : ℂ, a • w = v := ⟨n,c,e⟩
  rw [ratio,dite_eq_left h]
  exact smul_left_injective ℂ n (h.2.choose_spec.trans e.symm)

variable {s : PureDomain} {L : FlagLine s} {Γ : Subgroup s.G}
    {f g : s.D → L.m → ℂ}

lemma ratio_smul (hf : L.Form Γ f) (hg : L.Form Γ g) {x : s.D} (n : g x ≠ 0) :
    ratio (f x) (g x) • g x = f x := by
  obtain ⟨a,e⟩ := L.line_mul (hg.mem x) n (hf.mem x)
  rw [ratio_eq n e,e]

theorem ratio_invariant (hf : L.Form Γ f) (hg : L.Form Γ g) (k) (hk : k ∈ Γ) (x : s.D) :
    ratio (f (k • x)) (g (k • x)) = ratio (f x) (g x) := by
  rw [hf.eqvt _ hk,hg.eqvt _ hk]
  by_cases h : g x = 0
  · simp [ratio,h]
  have ne : L.R (s.r k) *ᵥ g x ≠ 0 := by
    intro e
    exact h (mulVec_injective_of_isUnit (L.unit (s.runit k)) (e.trans (mulVec_zero _).symm))
  apply ratio_eq ne
  rw [← mulVec_smul,ratio_smul hf hg h]

theorem ratio_hol (hf : L.Form Γ f) (hg : L.Form Γ g) {x : s.D} (n : g x ≠ 0) :
    HolAt (fun y => ratio (f y) (g y)) x := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp n
  change g x i ≠ 0 at hi
  apply (((hf.hol x).apply i).div ((hg.hol x).apply i) hi).congr
  filter_upwards [((hg.hol x).apply i).continuousAt.eventually_ne hi] with y hy
  apply (div_eq_iff hy).mpr
  exact (congrFun (ratio_smul hf hg (show g y ≠ 0 from fun e => hy (congrFun e i))) i).symm

private lemma projective_scale {M : FlagLine s} {d : ℕ} (p : Peak L)
    (h : s.G) (t : FlagLinePower L M d)
    (q : Control p h Γ) (hd : q.m ≤ d) (y : s.D) :
    ∃ v : M.m → ℂ, v ≠ 0 ∧ ∀ i,
      moment p t h Γ i y = sum p h Γ d y i • v := by
  obtain ⟨g,-,rfl⟩ := s.trans s.o y
  have ne := pow_ne_zero d (p.eta_ne (h⁻¹ * g))
  refine ⟨(p.eta (h⁻¹ * g)^d)⁻¹ • t.f (spark L g),
    smul_ne_zero (inv_ne_zero ne) ((t.zero _).not.mpr (spark_ne _ _)),fun i => ?_⟩
  rw [moment_eq t q hd,sum_eq,Pi.smul_apply,smul_eq_mul,smul_smul,
    mul_comm _ (raw p h Γ d g i),mul_assoc,mul_inv_cancel₀ ne,mul_one]

/-- The local immersion uses sections with a single common denominator. -/
def TangentForms (Γ : Subgroup s.G) (M : FlagLine s) (I : Type) (x : s.D) : Prop :=
  ∃ (f : I → s.D → M.m → ℂ) (i : I), (∀ j, M.Form Γ (f j)) ∧ f i x ≠ 0 ∧
    HolImmersionAt (fun y j => ratio (f j y) (f i y)) x

theorem peak_immersion [CManifold s.D] (p : Peak L) (w : SummableAction Γ)
    (x : s.D) : ∀ᶠ n : ℕ in atTop, TangentForms Γ (FlagLinePower.high L n) L.m x := by
  obtain ⟨h,-,rfl⟩ := s.trans s.o x
  obtain ⟨q⟩ := control p h w
  obtain ⟨i,ev⟩ := jets p w h
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))).eventually
    ((eventually_ge_atTop q.m).and ev)] with n hn
  obtain ⟨hd,hne,hi⟩ := hn
  let t := FlagLinePower.tall L n
  let f := moment p t h Γ
  have hf (j) := moment_form t q hd j
  have ni : f i (h • s.o) ≠ 0 := by
    obtain ⟨v,nv,e⟩ := projective_scale p h t q hd (h • s.o)
    exact (e i).trans_ne (smul_ne_zero hne nv)
  refine ⟨f,i,hf,ni,hi.congr ?_⟩
  filter_upwards [((hf i).hol (h • s.o)).continuousAt.eventually_ne ni] with y hy
  obtain ⟨v,nv,e⟩ := projective_scale p h t q hd y
  have ny : sum p h Γ (2^n) y i ≠ 0 := fun eq => hy ((e i).trans (by rw [eq,zero_smul]))
  funext j
  refine (ratio_eq hy ?_).symm
  change ((sum p h Γ (2^n) y i)⁻¹ * sum p h Γ (2^n) y j) •
    moment p t h Γ i y = moment p t h Γ j y
  rw [e,e,smul_smul,mul_comm _ (sum p h Γ (2^n) y j),mul_assoc,inv_mul_cancel₀ ny,mul_one]

theorem prime_immerses {m : PointedDomain} (p : m.Prime) :
    ∃ (l : m.PureDomainData) (L : FlagLine l.directStage),
      ∀ {K : m.Level}, m.IntegralNeat K →
        SeparatingForms l.directStage (m.deck K) ∧
        ∀ x : m.dom, ∀ᶠ n : ℕ in atTop,
          TangentForms (m.deck K) (FlagLinePower.high L n) L.m x := by
  obtain ⟨l⟩ := p.peak_data
  obtain ⟨L,⟨a⟩⟩ := pure_peak p l
  have : CManifold l.directStage.D := m.manifold
  exact ⟨l,L,fun {_} hc => ⟨a.peak.glow (pure_summable l hc),
    peak_immersion a.peak (pure_summable l hc)⟩⟩

end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.ratio_invariant
#print axioms JSP1045.PinkBridge.peak_immersion
#print axioms JSP1045.PinkBridge.prime_immerses
