import JSP1045.PrymNodeReadPeriods
import JSP1045.PrymNodeWindows
import JSP1045.PrymNodeLineWindow

/-! Each admissible algebraic pencil on the smoothing yields a whole
neighbourhood of radii on which the same cochain measures every arc. -/
noncomputable section
set_option maxHeartbeats 350000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Scheme Filter Topology
open OAI.NumberTheory.Transcendence LogFam LogSch Analytic
open Neck Metric OAI.NumberTheory.Transcendence.Betti
local notation "D" => ℂ × ℂ
variable {K R : Type} [Field K] [CommRing R] {P : SNC K}
    {ι : Type} [Fintype ι] {X Y : SchFT R} {φ : K →+* R}
    {q : SFT.Cart (Sp.map φ) X P.bar} {t : R} {c : ι → R} {p : Y ⟶ X}
    {y : Y.X.Raw} {m : (omega Y).Raw}
    {A H : (omega P.bar).Raw} {B : ι → (omega P.bar).Raw}
    {G : D → P.bar.X.pt ℂ} {g : D → Y.X.pt ℂ}
    {β : ℂ → (Sp R).pt ℂ} {C : ι → ℂ → ℂ}
    {v s a d : P.bar.X.Raw} {b : ι → P.bar.X.Raw} {k : D → ℂ}
local notation "E" => reading (P := P) G
local notation "L" => fun r => p.hom.rawMap (q.hom.rawMap r)

local notation "𝓕" => 𝓝[>] (0:ℝ)
local notation "u₀" => E s
local notation "a₀" => E a
local notation "d₀" => E d
local notation "b₀" => fun i => E (b i)
local notation "C₁" => fun i => C i ∘ Neck.time
local notation "C₂" => fun i => C i ∘ (Prod.snd : D → ℂ)

local notation "base" => fun ε : ℝ => β ((ε:ℂ)^2)
variable {Z : Type} {j : ∀ ε : ℝ, Y.π.An (β ((ε:ℂ)^2)) → Z}
    {δ : ∀ ε : ℝ, (cochain ℂ (Y.π.An (β ((ε:ℂ)^2)))).E 1} {T : D → Z}

theorem PencilRead.neck_chart [Smooth Y.π] (dim : ∀ i, Y.π.rdim i = 1)
    (h : PencilRead (P := P) q t c p y m A H B G g Neck.time β C₁)
    (sw : ∀ᶠ z in 𝓝 0, G z.swap = G z)
    (hk : k ∈ invariants) (hc : ∀ i, AnalyticAt ℂ (C i) 0)
    (root : ∀ᶠ z in 𝓝 (0:D), Neck.time z ≠ 0 →
      z.1-z.2 = k z * (g z).eval (L v * y))
    (e : Expansion P v A H B s a d b (G 0).support)
    (o : ∀ᶠ r in 𝓕, OnDisk Y base j δ m g T r Neck.time) :
    ∀ᶠ r in 𝓕, NeckWindow Y base j δ T r (coeff (numerator k a₀ d₀ b₀ C₁) u₀) := by
  filter_upwards [o,h.neck_periods dim sw hk hc root e] with r hr he
  exact ⟨g,m,hr,he⟩

theorem PencilRead.line_chart
    (h : PencilRead (P := P) q t c p y m A H B G g Prod.snd β C₂)
    (hk : AnalyticAt ℂ k 0) (nk : k 0 ≠ 0) (hc : ∀ i, AnalyticAt ℂ (C i) 0)
    (root : ∀ᶠ z in 𝓝 (0:D), z.2 ≠ 0 → k z = (g z).eval (L v * y))
    (e : Expansion P v A H B s a d b (G 0).support)
    (o : ∀ᶠ r in 𝓕, OnDisk Y base j δ m g T r Prod.snd) :
    let v₀ := polyValue Prod.snd C₂ a₀ d₀ b₀ / k
    (∀ z : D, z.2 = 0 → v₀ z = a₀ z / k z) ∧
    ∀ᶠ r in 𝓕, (∀ z ∈ ball (0:D) r, k z ≠ 0) ∧
      LineWindow Y base j δ T r (coeff v₀ u₀) := by
  refine ⟨fun z hz => ?_,?_⟩
  · simp [polyValue,hz]
  filter_upwards [o,h.flat_periods hk nk hc root e,
    shrink_disk (hk.continuousAt.eventually (eventually_ne_nhds nk))] with r hr he hn
  exact ⟨hn,⟨g,m,hr,he⟩⟩

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.PencilRead.neck_chart
#print axioms JSP1045.Prym.Graph.PencilRead.line_chart
