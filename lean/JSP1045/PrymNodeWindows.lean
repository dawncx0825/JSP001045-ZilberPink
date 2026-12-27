import JSP1045.PrymNodeTraceLimit
import JSP1045.PrymNeckShrink

/-! Integral tests on an entire disk. Both the vanishing and the
signed results refer to the same family of paths and the same cochain. -/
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

structure NeckWindow (Y : SFT S) (b : ℝ → S.pt ℂ) (j : ∀ ε, Y.π.An (b ε) → X)
    (c : ∀ ε, (cochain ℂ (Y.π.An (b ε))).E 1) (F : D → X)
    (R : ℝ) (H₀ : D → ℂ) : Prop where
  measured : ∃ g m, OnDisk Y b j c m g F R Neck.time ∧
    Profile H₀ R ∧ ∀ ε : ℝ, 0 < ε → Measures Y g (b ε) m H₀ R ε

variable {H : D → ℂ}
theorem NeckWindow.slow (o : NeckWindow Y b j c F R H) (hr : 0 < r) (sr : r < R)
    (e : ∀ ε (i : I), f (ε,1) i = F (Neck.pt ε (Path.segment ε r i))) :
    HasSlow Z j c f := by
  obtain ⟨_,_,win,pr,h⟩ := o.measured
  exact ⟨_,pr.slow r hr sr.le,win.half pr h hr sr.le e⟩

theorem NeckWindow.turn (o : NeckWindow Y b j c F R H) (hr : 0 < R)
    (e : ∀ ε (i : I), f (ε,1) i = F (mid ε (Path.segment 0 (2 * Real.pi) i))) :
    HasLimit Z j c f ((2 * Real.pi) • (H 0 * Complex.I)) := by
  obtain ⟨_,_,win,pr,h⟩ := o.measured
  exact win.circle pr h hr e

theorem NeckWindow.vanish (o : NeckWindow Y b j c F R A)
    (zero : ∀ z ∈ ball (0:D) R, a z = 0) (hr : 0 < r) (sr : r < R)
    (e : ∀ ε (i : I), f (ε,1) i = F (Neck.pt ε (Path.segment ε r i))) :
    HasLimit Z j c f 0 := by
  obtain ⟨_,_,win,pr,h⟩ := o.measured
  exact ⟨_,pr.zero_central_half zero hr sr,win.half pr h hr sr.le e⟩

theorem NeckWindow.signed (o : NeckWindow Y b j c F R A)
    (central : CentralDisk y s a α R) (nk : k 0 ≠ 0)
    (root : ∀ z ∈ ball (0:D) R, z.1 - z.2 = k z * y z) (hr : 0 < r) (sr : r < R)
    (e : ∀ ε (i : I), f (ε,1) i = F (Neck.pt ε (Path.segment ε r i))) :
    ∃ ζ : ℂ, (ζ = 1 ∨ ζ = -1) ∧ (∀ x ∈ Icc 0 r, y (ax x) * ζ = s (ax x)) ∧
      HasLimit Z j c f (ζ * lineValue (coeff α u) 0 r 0) := by
  obtain ⟨_,_,win,pr,h⟩ := o.measured
  obtain ⟨hy,hs,sq,rt,ha⟩ := central.axis sr root
  exact win.half_limit pr h hr sr.le e nk hy hs sq rt ha

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.NeckWindow.signed
#print axioms JSP1045.Prym.Graph.NeckWindow.vanish
