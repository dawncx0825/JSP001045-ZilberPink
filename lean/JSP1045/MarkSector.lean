import JSP1045.MarkLocalSystem
import JSP1045.MotionPatch
import OAI.AlgebraicGeometry.ZilberPink.Period.System

/-! Logarithms along motions in an affine chart. The chart can be a single
complex fibre inside a larger base carrying the marked period system. -/
noncomputable section
namespace JSP1045.BettiFrame

open AlgebraicGeometry Set Filter Topology
open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.AG
open OAI.AlgebraicGeometry.ZilberPink.Period
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.Groups OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

variable {G : AGp (Sp ℂ)} (d : G.SemiData) {i : FI} {X : AffineSystem i}
variable {κ : Type} [Fintype κ] {V : Set (κ → ℂ)} [Fact (ZLC V)]
    {j : (κ → ℂ) → Points d} {ρ : (κ → ℂ) → i → ℂ}
    {ι : Type} [Fintype ι] {f : (ι → ℂ) → κ → ℂ} {a : ι → ℂ}

theorem hol_chart (hj : Morph (V.domRestrict j)) (hf : AnalyticAt ℂ f a)
    (hv : ∀ᶠ y in 𝓝 a, f y ∈ V) : HolAt (j ∘ f) a := by
  have hr : ∀ᶠ y in 𝓝 a, f y ∈ range (Subtype.val : V → κ → ℂ) := by
    rwa [Subtype.range_val]
  obtain ⟨r,hr,e⟩ := motion_lift imm_val (holAt_iff.mpr hf) hr
  exact ((hj.holAt _).comp hr).congr (e.mono fun _ ht => congrArg j ht)

/-- A continuously chosen logarithm on a sector in one fibre is analytic
along motions. No analyticity of the chosen sector marking is assumed. -/
theorem sector_log_analytic (hg : X.Good) (k : X.patch)
    (hj : Morph (V.domRestrict j)) (hρ : Continuous ρ)
    {u : X.H.Mark → LieG G} (hu : ContinuousOn u (X.H.loc ⁻¹' (X.coords ⁻¹' (ρ '' V))))
    (hf : AnalyticAt ℂ f a) (hv : ∀ᶠ y in 𝓝 a, f y ∈ V)
    (hs : ∀ᶠ y in 𝓝 a, ρ (f y) ∈ X.U k)
    (he : ∀ᶠ y in 𝓝 a, expG d (u (X.lift k (ρ (f y)))) = j (f y)) :
    AnalyticAt ℂ (fun y => u (X.lift k (ρ (f y)))) a := by
  have hl : ContinuousAt (X.lift k ∘ ρ ∘ f) a :=
    (hg.continuousOn k _ hs.self_of_nhds).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hρ.continuousAt.comp hf.continuousAt,hs⟩)
  have hm : ∀ᶠ y in 𝓝 a, (X.lift k ∘ ρ ∘ f) y ∈ X.H.loc ⁻¹' (X.coords ⁻¹' (ρ '' V)) := by
    filter_upwards [hs,hv] with y hy hy'
    exact ⟨_,hy',(hg.section_lift k _ hy).symm⟩
  have hc : ContinuousAt (u ∘ X.lift k ∘ ρ ∘ f) a :=
    (hu _ hm.self_of_nhds).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hl,hm⟩)
  exact holAt_iff.mp (hol_log d hc (hol_chart d hj hf hv) he)

variable {S : Set (i → ℂ)} [Fact (ZLC S)] {b : (i → ℂ) → Points d}

/-- On a fixed semiabelian target there is one logarithm on the entire
universal marking, hence compatible choices on all sectors at once. -/
theorem model_log_exists (hj : Morph (S.domRestrict b)) (hv : X.base ⊆ S) :
    Nonempty (LogMarking d (H := X.H) (b ∘ X.coords)) := by
  apply logMarking_nonempty
  have h : Continuous X.coords :=
    continuous_pi fun _ => (continuous_apply _).comp Sol.isEmbedding.continuous
  exact hj.continuous.comp (h.subtype_mk (fun x => hv ⟨x,rfl⟩))

theorem model_sector_log (hg : X.Good) (k : X.patch)
    (hj : Morph (S.domRestrict b)) (hv : X.base ⊆ S)
    (L : LogMarking d (H := X.H) (b ∘ X.coords))
    {p : (ι → ℂ) → i → ℂ} (hp : AnalyticAt ℂ p a)
    (hs : ∀ᶠ y in 𝓝 a, p y ∈ X.U k) :
    AnalyticAt ℂ (fun y => L.log (X.lift k (p y))) a ∧
    ∀ᶠ y in 𝓝 a, expG d (L.log (X.lift k (p y))) = b (p y) := by
  have he : ∀ᶠ y in 𝓝 a, expG d (L.log (X.lift k (p y))) = b (p y) :=
    hs.mono fun y hy => (L.projects _).trans (congrArg b (hg.section_lift k _ hy))
  exact ⟨sector_log_analytic d hg k hj (ρ := id) continuous_id L.log.continuous.continuousOn
    hp (hs.mono fun y hy => hv ⟨_,hg.section_lift k _ hy⟩) hs he,he⟩

end JSP1045.BettiFrame

#print axioms JSP1045.BettiFrame.sector_log_analytic
#print axioms JSP1045.BettiFrame.model_sector_log
