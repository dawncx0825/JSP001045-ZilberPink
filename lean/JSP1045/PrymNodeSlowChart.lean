import JSP1045.PrymNodeArcTest
import JSP1045.PrymNodeWindows
import JSP1045.PrymNodeLineWindow

/-! Uniform growth of the actual cochain on each eligible arc. The
right window may contain deleted points with logarithmic poles. -/
noncomputable section
set_option maxHeartbeats 230000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Scheme Filter Topology Metric Set
open OAI.NumberTheory.Transcendence LogFam LogSch Analytic Betti
open Neck Near.Vary
open scoped unitInterval
local notation "D" => ℂ × ℂ
variable {S : Scheme.{0}} {Y : SFT S} {b : ℝ → S.pt ℂ} {X : Type}
    {R : ℝ} {c : ∀ ε, (cochain ℂ (Y.π.An (b ε))).E 1}
    {j : ∀ ε, Y.π.An (b ε) → X} {F : D → X} {H : D → ℂ}
local notation "Z" => fun ε => Y.π.An (b ε)

theorem NeckWindow.slow_test (o : NeckWindow Y b j c F R H) :
    NeckTest (HasSlow Z j c) F R :=
  ⟨fun hr sr e => o.slow hr sr e,fun hr e => (o.turn hr e).slow⟩

theorem LineWindow.slow_test (o : LineWindow Y b j c F R H) :
    LineTest (HasSlow Z j c) F R :=
  fun hl hw el ew e => (o.line hl hw el ew e).slow

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.NeckWindow.slow_test
#print axioms JSP1045.Prym.Graph.LineWindow.slow_test
