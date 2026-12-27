import JSP1045.PrymNodeContinuity
import JSP1045.PrymNodeLink

/-! The lifted smoothing over a punctured axis and its projection
to a constant curve, with the same lift on the central fibre. -/
noncomputable section
set_option maxHeartbeats 300000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Scheme Filter Topology
open OAI.NumberTheory.Transcendence Analytic
local notation "D" => ℂ × ℂ
variable {S T U V : Scheme.{0}} {Y : SFT S} {Z : SFT T} {P : SFT U} {A : SFT V}
    {ρ : S ⟶ T} {σ : U ⟶ V} {φ : S ⟶ U} {μ : T ⟶ V}
    (j : SFT.Cart ρ Y Z) (a : SFT.Cart σ P A)
    (h : Y.X ⟶ P.X) (d : Z.X ⟶ A.X)
    (b : ℂ → S.pt ℂ) (w : U.pt ℂ) (q : ℂ → T.pt ℂ)
    (F : D → Z.X.pt ℂ) (τ : D → ℂ) (G : D → P.X.pt ℂ) (g : D → Y.X.pt ℂ)

structure Aligned : Prop where
  time : HolAt τ 0
  zero : τ 0 = 0
  hol : HolAt F 0
  central : HolAt G 0
  respects : ∀ z t, d.pt (F z) = d.pt (F t) → G z = G t
  compare : ∀ᶠ z in 𝓝 0, a.hom.pt (G z) = d.pt (F z)
  base : ∀ᶠ z in 𝓝 0, P.π.pt (G z) = w
  project : ∀ᶠ z in 𝓝 0, τ z ≠ 0 → HolAt g z ∧ j.hom.pt (g z) = F z ∧
    Y.π.pt (g z) = b (τ z) ∧ h.pt (g z) = G z

variable {b w q F τ G g}
theorem align_chart [T2Space (V.pt ℂ)]
    (over : h ≫ P.π = Y.π ≫ φ) (sq : j.hom ≫ d = h ≫ a.hom)
    (aux : d ≫ A.π = Z.π ≫ μ) (maps : ρ ≫ μ = φ ≫ σ)
    (hq : ContinuousAt q 0) (hf : HolAt F 0) (ht : HolAt τ 0) (zero : τ 0 = 0)
    (hn : ∃ᶠ z in 𝓝 0, τ z ≠ 0)
    (proj : ∀ᶠ z in 𝓝 0, Z.π.pt (F z) = q (τ z))
    (axis : ∀ᶠ t in 𝓝[≠] (0:ℂ), HolAt b t ∧ ρ.pt (b t) = q t ∧ φ.pt (b t) = w) :
    ∃ G g, Aligned j a h d b w F τ G g := by
  have anchor := anchor_disk d aux maps hq ht.continuousAt zero proj axis
  obtain ⟨G,g,c,r,e⟩ := chart_link j a h d over sq hf ht zero hn proj anchor axis
  exact ⟨G,g,ht,zero,hf,c,r,e.mono fun _ u => u.1,e.mono fun _ u => u.2.1,
    e.mono fun _ u => u.2.2⟩

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.align_chart
