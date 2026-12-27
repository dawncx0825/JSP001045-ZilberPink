import JSP1045.PinkPureProduct
import JSP1045.PinkPureImmersion

/-! Coordinates by moderate forms on fixed prime projections. The family
of targets, lines and arithmetic levels is fixed before varying the point;
the local forms and the lower bound on the weight can vary with it. -/

noncomputable section
namespace JSP1045.PinkBridge
open OAI.AlgebraicGeometry.ZilberPink Pink PointedDomain PurePeriod
open OAI.NumberTheory.Transcendence Groups Filter Topology Analytic

variable {m : PointedDomain}

structure PrimeForms (m : PointedDomain) where
  a : PrimeArrow m
  level : a.target.Level
  neat : a.target.IntegralNeat level
  data : a.target.PureDomainData
  line : FlagLine data.directStage
  peak : Peak line

namespace PrimeForms
variable (r : PrimeForms m)

abbrev group := r.a.target.deck r.level
abbrev lamp (n : ℕ) := FlagLinePower.high r.line n
abbrev atPt := r.a.f.onDom

def AtLevel (K : m.Level) : Prop :=
  ∀ g ∈ m.Gamma K, r.a.f.φ g ∈ r.a.target.Gamma r.level

theorem AtLevel.mono {r : PrimeForms m} {K K' : m.Level} (h : r.AtLevel K)
    (e : K'.val ≤ K.val) : r.AtLevel K' :=
  fun g hg => h g (Gamma_mono e hg)

def Ratios (n : ℕ) (x : m.dom) (f : m.dom → r.line.m → ℂ) : Prop :=
  ∃ (u : r.line.m → r.a.target.dom → (r.lamp n).m → ℂ) (j : r.line.m),
    (∀ i, (r.lamp n).Form r.group (u i)) ∧ u j (r.atPt x) ≠ 0 ∧
    ∀ y i, f y i = ratio (u i (r.atPt y)) (u j (r.atPt y))

theorem Ratios.invariant {r : PrimeForms m} {n : ℕ} {x : m.dom} {f}
    (h : r.Ratios n x f) {K : m.Level} (hk : r.AtLevel K) (g) (hg : g ∈ m.Gamma K)
    (y : m.dom) : f (m.act g y) = f y := by
  obtain ⟨u,j,hu,-,e⟩ := h
  funext i
  rw [e,e,atPt,r.a.f.act (m.Gamma_moves K hg)]
  exact ratio_invariant (hu i) (hu j) ⟨_,r.a.f.moves (m.Gamma_moves K hg)⟩ (hk g hg) _

theorem separates : SeparatingForms r.data.directStage r.group := by
  have : CManifold r.data.directStage.D := r.a.target.manifold
  exact r.peak.glow (pure_summable r.data r.neat)

theorem sep (x y : m.dom) (h : ∀ g ∈ r.group, g • r.atPt x ≠ r.atPt y) :
    ∀ᶠ n in atTop, (r.lamp n).Sep r.group (r.atPt x) (r.atPt y) := by
  have : CManifold r.data.directStage.D := r.a.target.manifold
  obtain ⟨n,hn⟩ := r.peak.sep (pure_summable r.data r.neat) (r.atPt x) (r.atPt y) h
  filter_upwards [eventually_ge_atTop n] with d hd
  induction d,hd using Nat.le_induction with
  | base => exact hn
  | succ d _ ih => exact (FlagLinePower.double _).sep ih

theorem jets (x : m.dom) : ∀ᶠ n : ℕ in atTop,
    TangentForms r.group (r.lamp n) r.line.m (r.atPt x) := by
  have : CManifold r.data.directStage.D := r.a.target.manifold
  exact peak_immersion r.peak (pure_summable r.data r.neat) _

theorem exists_of_prime (a : PrimeArrow m) (K : a.target.Level)
    (h : a.target.IntegralNeat K) :
    ∃ r : PrimeForms m, r.a = a ∧ ∀ g, (r.a.f.φ g ∈ r.a.target.Gamma r.level ↔
      a.f.φ g ∈ a.target.Gamma K) := by
  obtain ⟨l⟩ := a.prime.peak_data
  obtain ⟨L,⟨q⟩⟩ := pure_peak a.prime l
  exact ⟨⟨a,K,h,l,L,q.peak⟩,rfl,fun _ => Iff.rfl⟩
end PrimeForms

variable {I : Type} [Fintype I] {r : I → PrimeForms m}

theorem chart_by_ratios (h : SeparatesRays (fun i => (r i).a)) (x : m.dom) :
    ∀ᶠ n : ℕ in atTop, ∃ F : m.dom → ∀ i, (r i).line.m → ℂ,
      (∀ i, (r i).Ratios n x (fun y => F y i)) ∧ HolImmersionAt F x := by
  filter_upwards [eventually_all.mpr fun i => (r i).jets x] with n hn
  unfold TangentForms at hn
  choose u j hu nz hi using hn
  let f (i : I) (y : (r i).a.target.dom) (k : (r i).line.m) :=
    ratio (u i k y) (u i (j i) y)
  exact ⟨fun y i => f i ((r i).atPt y),fun i => ⟨u i,j i,hu i,nz i,fun _ _ => rfl⟩,
    h.compose x (Y := fun i => (r i).line.m → ℂ) f hi⟩

theorem pure_charts (p : m.P.Red) :
    ∃ (K : m.Level) (I : Type) (_ : Fintype I) (r : I → PrimeForms m),
      DefinedOver.LevelNeat K.val ∧ (∀ i, (r i).AtLevel K) ∧
      SeparatesRays (fun i => (r i).a) ∧ ∀ x : m.dom, ∀ᶠ n : ℕ in atTop,
      ∃ F : m.dom → ∀ i, (r i).line.m → ℂ,
      (∀ i, (r i).Ratios n x (fun y => F y i)) ∧ HolImmersionAt F x ∧
      ∀ g ∈ m.Gamma K, ∀ y, F (m.act g y) = F y := by
  obtain ⟨I,fi,a,ha⟩ := separates_rays p
  obtain ⟨K,L,hk,hl,sub⟩ := small_prime_levels a
  choose r er eq using fun i => PrimeForms.exists_of_prime (a i) (L i) (hl i)
  have h (i) : (r i).AtLevel K := fun g hg => (eq i g).mpr (sub i g hg)
  have t : SeparatesRays (fun i => (r i).a) := (funext er : (fun i => (r i).a) = a).symm ▸ ha
  refine ⟨K,I,fi,r,hk,h,t,fun x => (chart_by_ratios t x).mono ?_⟩
  rintro n ⟨F,hf,imm⟩
  exact ⟨F,hf,imm,fun g hg y => funext fun i => (hf i).invariant (h i) g hg y⟩

end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.PrimeForms.sep
#print axioms JSP1045.PinkBridge.PrimeForms.separates
#print axioms JSP1045.PinkBridge.pure_charts
