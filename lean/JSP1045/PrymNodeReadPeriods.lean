import JSP1045.PrymNodeExpansion
import JSP1045.PrymNodePencilRoot
import JSP1045.PrymNodePencilFlat

/-! Uniform domains for the two kinds of actual period integrals.
Only the scalar coefficients are required to extend over time zero. -/
noncomputable section
set_option maxHeartbeats 350000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Scheme Filter Topology
open OAI.NumberTheory.Transcendence LogFam LogSch Analytic
open Neck Metric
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

theorem PencilRead.neck_periods [Smooth Y.π] (dim : ∀ i, Y.π.rdim i = 1)
    (h : PencilRead (P := P) q t c p y m A H B G g Neck.time β C₁)
    (sw : ∀ᶠ z in 𝓝 0, G z.swap = G z)
    (hk : k ∈ invariants) (hc : ∀ i, AnalyticAt ℂ (C i) 0)
    (root : ∀ᶠ z in 𝓝 (0:D), Neck.time z ≠ 0 →
      z.1-z.2 = k z * (g z).eval (L v * y))
    (e : Expansion P v A H B s a d b (G 0).support) :
    let f := coeff (numerator k a₀ d₀ b₀ C₁) u₀
    ∀ᶠ r in 𝓕, Profile f r ∧
      ∀ ε : ℝ, 0 < ε → Measures Y g (β ((ε:ℂ)^2)) m f r ε :=
  (h.neck dim sw hk (fun i => time_comp (hc i)) root
    e.param e.leading e.first e.second e.basis).uniform

theorem PencilRead.flat_periods
    (h : PencilRead (P := P) q t c p y m A H B G g Prod.snd β C₂)
    (hk : AnalyticAt ℂ k 0) (nk : k 0 ≠ 0) (hc : ∀ i, AnalyticAt ℂ (C i) 0)
    (root : ∀ᶠ z in 𝓝 (0:D), z.2 ≠ 0 → k z = (g z).eval (L v * y))
    (e : Expansion P v A H B s a d b (G 0).support) :
    let f := coeff (polyValue Prod.snd C₂ a₀ d₀ b₀ / k) u₀
    ∀ᶠ r in 𝓕, ContinuousOn f (ball 0 r) ∧
      ∀ᶠ ε : ℝ in 𝓕, ∀ z ∈ ball (0:D) r, z.2 = (ε:ℂ)^2 →
        FlatAt Y g (β ((ε:ℂ)^2)) m f z := by
  have ac : ∀ i, AnalyticAt ℂ (C₂ i) 0 := fun i =>
    (show AnalyticAt ℂ (C i) (Prod.snd (0:D)) from hc i).comp analyticAt_snd
  have ok := (h.flat hk nk ac root e.param e.leading e.first e.second e.basis).uniform
  filter_upwards [ok] with r hr
  refine ⟨hr.1,?_⟩
  filter_upwards [self_mem_nhdsWithin] with ε pos z hz eq
  have ne := eq.trans_ne (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (show 0 < ε from pos).ne'))
  have a := hr.2 z hz ne
  rw [eq] at a
  exact a

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.PencilRead.neck_periods
#print axioms JSP1045.Prym.Graph.PencilRead.flat_periods
