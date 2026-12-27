import OAI.NumberTheory.Transcendence.Geo.Along.An
import OAI.NumberTheory.Transcendence.Geo.An.Eval

/-! Lift a punctured analytic chart through an arbitrary cartesian
arrow. The source curve requires no extension over the centre. -/
noncomputable section
set_option maxHeartbeats 220000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Scheme Filter Topology
open OAI.NumberTheory.Transcendence Analytic
variable {S T : Scheme.{0}} {X : SFT S} {Y : SFT T} {v : S ⟶ T}
    {D : Type} [TopologicalSpace D] [Plots D] {b : ℂ → S.pt ℂ} {q : ℂ → T.pt ℂ}
    {g : D → Y.X.pt ℂ} {τ : D → ℂ} {x : D}

def liftChart (p : SFT.Cart v X Y) (x₀ : X.X.pt ℂ) (g : D → Y.X.pt ℂ)
    (u : D → S.pt ℂ) (z : D) : X.X.pt ℂ := by
  classical
  exact if h : Y.π.pt (g z) = v.pt (u z) then
    ((p.ptHomeo (s := u z) rfl).symm ⟨g z,h⟩).val else x₀

lemma liftChart_eq (p : SFT.Cart v X Y) (x₀ : X.X.pt ℂ) {u : D → S.pt ℂ}
    (h : Y.π.pt (g x) = v.pt (u x)) :
    p.hom.pt (liftChart p x₀ g u x) = g x ∧ X.π.pt (liftChart p x₀ g u x) = u x := by
  classical
  rw [liftChart,dite_eq_left h]
  exact ⟨congrArg Subtype.val ((p.ptHomeo (s := u x) rfl).apply_symm_apply ⟨g x,h⟩),((p.ptHomeo (s := u x) rfl).symm ⟨g x,h⟩).prop⟩

theorem liftChart_hol (p : SFT.Cart v X Y) (x₀ : X.X.pt ℂ)
    (hg : HolAt g x) (ht : HolAt τ x) (h0 : τ x = 0)
    (hp : ∀ᶠ z in 𝓝 x, Y.π.pt (g z) = q (τ z))
    (hb : ∀ᶠ t in 𝓝[≠] (0:ℂ), HolAt b t ∧ v.pt (b t) = q t) :
    let l := liftChart p x₀ g (b ∘ τ)
    ∀ᶠ z in 𝓝 x, τ z ≠ 0 →
      HolAt l z ∧ p.hom.pt (l z) = g z ∧ X.π.pt (l z) = b (τ z) := by
  let l := liftChart p x₀ g (b ∘ τ)
  have t0 := ht.continuousAt.tendsto
  rw [h0] at t0
  have matches' : ∀ᶠ z in 𝓝 x, τ z ≠ 0 → HolAt b (τ z) ∧
      p.hom.pt (l z) = g z ∧ X.π.pt (l z) = b (τ z) := by
    filter_upwards [hp,t0.eventually (eventually_nhdsWithin_iff.mp hb)] with z he k hn
    obtain ⟨h₁,h₂⟩ := k hn
    exact ⟨h₁,liftChart_eq (u := b ∘ τ) p x₀ (he.trans h₂.symm)⟩
  filter_upwards [matches'.eventually_nhds,hg.eventually,ht.eventually] with z hz hol tm nz
  refine ⟨?_,(hz.self_of_nhds nz).2⟩
  have good : ∀ᶠ y in 𝓝 z, p.hom.pt (l y) = g y ∧ X.π.pt (l y) = b (τ y) := by
    filter_upwards [hz,tm.continuousAt.eventually (eventually_ne_nhds nz)] with y h n
    exact (h n).2
  rw [p.pb.regAt_pt_iff]
  exact ⟨hol.congr (good.mono fun _ h => h.1.symm),
    ((hz.self_of_nhds nz).1.comp tm).congr (good.mono fun _ h => h.2.symm)⟩

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.liftChart_hol
