import JSP1045.PrymNodeLineTrack
import JSP1045.PrymNeckOnSheet

/-! Compare an actual path in the smooth fibres with its central
arc. The square and numerator equations determine the required sheet,
so the conclusion makes no prior choice of sign. -/
noncomputable section
set_option maxHeartbeats 310000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Scheme Filter Topology Metric Set
open OAI.NumberTheory.Transcendence LogFam LogSch Analytic Betti
open Neck Near.Vary
open scoped unitInterval
local notation "D" => ℂ × ℂ
local notation "𝓕" => 𝓝[>] (0:ℝ)
variable {S : Scheme.{0}} {Y : SFT S} {b : ℝ → S.pt ℂ} {X : Type}
    {g : D → Y.X.pt ℂ} {m : (omega Y).Raw} {R r : ℝ}
    {c : ∀ ε, (cochain ℂ (Y.π.An (b ε))).E 1}
    {j : ∀ ε, Y.π.An (b ε) → X} {F : D → X} {f : Strip X}
    {y s k a d u α : D → ℂ} {ι : Type} [Fintype ι] {B C : ι → D → ℂ}
local notation "A" => coeff (numerator k a d B C) u
local notation "ax" => fun x : ℝ => ((x:ℂ),(0:ℂ))
local notation "Z" => fun ε => Y.π.An (b ε)

theorem OnDisk.half_limit (o : OnDisk Y b j c m g F R Neck.time) (pr : Profile A R)
    (h : ∀ ε : ℝ, 0 < ε → Measures Y g (b ε) m A R ε)
    (hr : 0 < r) (sr : r ≤ R)
    (e : ∀ ε (i : I), f (ε,1) i = F (Neck.pt ε (Path.segment ε r i)))
    (nk : k 0 ≠ 0)
    (hy : ContinuousOn (y ∘ ax) (Icc 0 r)) (hs : ContinuousOn (s ∘ ax) (Icc 0 r))
    (eq : ∀ x ∈ Icc 0 r, (y (ax x))^2 = (s (ax x))^2)
    (root : ∀ x ∈ Icc 0 r, (x:ℂ) = k (ax x) * y (ax x))
    (ha : ∀ x ∈ Icc 0 r, a (ax x) = s (ax x) * α (ax x)) :
    ∃ ζ : ℂ, (ζ = 1 ∨ ζ = -1) ∧ (∀ x ∈ Icc 0 r, y (ax x) * ζ = s (ax x)) ∧
      HasLimit Z j c f (ζ * lineValue (coeff α u) 0 r 0) := by
  obtain ⟨ζ,hζ,sign,_,lim⟩ := pr.on_sheet hr sr nk hy hs eq root ha
  exact ⟨ζ,hζ,sign,_,lim,o.half pr h hr sr e⟩

theorem OnDisk.zero_circle (o : OnDisk Y b j c m g F R Neck.time) (pr : Profile A R)
    (h : ∀ ε : ℝ, 0 < ε → Measures Y g (b ε) m A R ε)
    (hr : 0 < R) (ha : a 0 = 0)
    (e : ∀ ε (i : I), f (ε,1) i = F (mid ε (Path.segment 0 (2 * Real.pi) i))) :
    HasLimit Z j c f 0 := by
  have t := o.circle pr h hr e
  rw [zero_residue _ _ _ _ _ _ ha,zero_mul,smul_zero] at t
  exact t

variable {l w : ℝ × I → ℂ} {v : D → ℂ}
local notation "seg" => chord (l (0,1)) (w (0,1)) 0

theorem OnDisk.line_limit (o : OnDisk Y b j c m g F R Prod.snd)
    (hv : ContinuousOn (coeff v u) (ball 0 R))
    (h : ∀ᶠ ε : ℝ in 𝓕, ∀ z ∈ ball (0:D) R, z.2 = (ε:ℂ)^2 → FlatAt Y g (b ε) m (coeff v u) z)
    (hl : ContinuousAt l (0,1)) (hw : ContinuousAt w (0,1))
    (el : ‖l (0,1)‖ < R) (ew : ‖w (0,1)‖ < R)
    (e : ∀ ε (i : I), f (ε,1) i = F (chord (l (ε,1)) (w (ε,1)) ((ε:ℂ)^2) i))
    (hy : ContinuousOn (y ∘ seg) (Icc 0 1))
    (hs : ContinuousOn (s ∘ seg) (Icc 0 1))
    (eq : ∀ x ∈ Icc 0 1, (y (seg x))^2 = (s (seg x))^2)
    (nz : ∀ x ∈ Icc 0 1, y (seg x) ≠ 0)
    (ha : ∀ x ∈ Icc 0 1, v (seg x) = s (seg x) * α (seg x) / y (seg x)) :
    ∃ ζ : ℂ, (ζ = 1 ∨ ζ = -1) ∧ (∀ x ∈ Icc 0 1, y (seg x) * ζ = s (seg x)) ∧
      HasLimit Z j c f (ζ * lineValue (coeff α u) (l (0,1)) (w (0,1)) 0) := by
  obtain ⟨ζ,hζ,sign,val⟩ := chord_on_sheet (u := u) hy hs eq nz ha
  exact ⟨ζ,hζ,sign,val ▸ o.line hv h hl hw el ew e⟩

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.OnDisk.half_limit
#print axioms JSP1045.Prym.Graph.OnDisk.line_limit
