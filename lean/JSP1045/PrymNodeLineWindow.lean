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

structure LineWindow (Y : SFT S) (b : ℝ → S.pt ℂ) (j : ∀ ε, Y.π.An (b ε) → X)
    (c : ∀ ε, (cochain ℂ (Y.π.An (b ε))).E 1) (F : D → X)
    (R : ℝ) (H : D → ℂ) : Prop where
  measured : ∃ g m, OnDisk Y b j c m g F R Prod.snd ∧ ContinuousOn H (ball 0 R) ∧
    ∀ᶠ ε : ℝ in 𝓕, ∀ z ∈ ball (0:D) R, z.2 = (ε:ℂ)^2 → FlatAt Y g (b ε) m H z

variable {l w : ℝ × I → ℂ} {v H : D → ℂ}
    (hl : ContinuousAt l (0,1)) (hw : ContinuousAt w (0,1))
    (el : ‖l (0,1)‖ < R) (ew : ‖w (0,1)‖ < R)
    (e : ∀ ε (i : I), f (ε,1) i = F (chord (l (ε,1)) (w (ε,1)) ((ε:ℂ)^2) i))
local notation "seg" => chord (l (0,1)) (w (0,1)) 0
include hl hw el ew e

theorem LineWindow.line (o : LineWindow Y b j c F R H) :
    HasLimit Z j c f (lineValue H (l (0,1)) (w (0,1)) 0) := by
  obtain ⟨_,_,win,pr,h⟩ := o.measured
  exact win.line pr h hl hw el ew e

theorem LineWindow.vanish (o : LineWindow Y b j c F R (coeff v u))
    (zero : ∀ z ∈ ball (0:D) R, a z = 0)
    (form : ∀ z : D, z.2 = 0 → v z = a z / y z) :
    HasLimit Z j c f 0 := by
  have v₀ := o.line hl hw el ew e
  rw [zero_central_line zero form el ew] at v₀
  exact v₀

theorem LineWindow.signed (o : LineWindow Y b j c F R (coeff v u))
    (central : CentralDisk y s a α R)
    (nz : ∀ z ∈ ball (0:D) R, y z ≠ 0)
    (form : ∀ z : D, z.2 = 0 → v z = a z / y z) :
    ∃ ζ : ℂ, (ζ = 1 ∨ ζ = -1) ∧ (∀ x ∈ Icc 0 1, y (seg x) * ζ = s (seg x)) ∧
      HasLimit Z j c f (ζ * lineValue (coeff α u) (l (0,1)) (w (0,1)) 0) := by
  obtain ⟨_,_,win,pr,h⟩ := o.measured
  obtain ⟨cy,cs,sq,ny,ha⟩ := central.line el ew nz form
  exact win.line_limit pr h hl hw el ew e cy cs sq ny ha

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.LineWindow.signed
#print axioms JSP1045.Prym.Graph.LineWindow.vanish
