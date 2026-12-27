import JSP1045.PrymNodeColumnAxis
import JSP1045.PrymNodeReadEquation
import JSP1045.PrymNodePeriodCharts
import JSP1045.PrymNodeFinalDisk
noncomputable section
set_option maxHeartbeats 320000
namespace JSP1045.Prym.WholeCover
open AlgebraicGeometry CategoryTheory Scheme Filter Topology
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems Analytic
open OAI.AlgebraicGeometry.ZilberPink Jacobi
open Graph
local notation "D" => ℂ × ℂ
variable {K J : Hall} {X : SchFT K.A} {L : X.X.Line} {s h : X.X.Raw}
    {W : BranchSystem L s h X.π} {u : Pass J K} {C : FreeBase (hallChart J) W.ι}
    (F : WholeCover W u C) {k R : Type} [Field k] [CommRing R]
    {P : SNC k} {A Y : SchFT R} {φ : k →+* R}
    {ρ : Sp R ⟶ Sp C.Y.A} {σ : Sp k ⟶ Sp K.A}
    (j : SFT.Cart ρ Y F.curve) (a : SFT.Cart σ P.bar X)
    (p : Y ⟶ A) (q : SFT.Cart (Sp.map φ) A P.bar)
    (w : (Sp k).pt ℂ) (β : ℂ → (Sp R).pt ℂ)
open OAI.NumberTheory.Transcendence LogFam LogSch Betti
open TopologicalSpace
open scoped unitInterval
attribute [local implicit_reducible] WholeCover.curve
local notation "𝓕" => 𝓝[>] (0:ℝ)
local notation "𝒵" => fun ε : ℝ => Y.π.An (β ((ε:ℂ)^2))
variable (Q : ℂ × I → (Sp C.Y.A).pt ℂ) {ι : Type} [Fintype ι]
    {t : R} {c : ι → R} {y : Y.X.Raw} {U : TopologicalSpace.Opens P.bar.X}
    {m : (omega Y).Raw} {l : (logOmega P).Raw}
variable {F j a p q w β Q} {col : LocalColumn P (a.hom.lineMap L) (a.hom.rawMap s) U q t c p y m l}
    {W₀ : Set (F.curve.X.pt ℂ)} {δ : ∀ ε : ℝ, (cochain ℂ (Y.π.An (β ((ε:ℂ)^2)))).E 1}
    (H : F.ColumnAxis j a p q w β Q col W₀ δ)
    {T : D → F.curve.X.pt ℂ} {τ : D → ℂ} {G : D → P.bar.X.pt ℂ}
    {g : D → Y.X.pt ℂ}
    {v : X.X.Raw}
open Near.Vary Neck Metric
local notation "E" => reading (P := P)
local notation "J₀" => fun (ε : ℝ) (x : 𝒵 ε) => j.hom.pt (Subtype.val x)
local notation "b₀" => fun ε : ℝ => β ((ε:ℂ)^2)
local notation "d₀" => F.D.p ≫ F.q
local notation "A₀" => Aligned j a (p.hom ≫ q.hom) (d₀) β w T
local notation "xp" => Expansion P (a.hom.rawMap v) col.A col.H col.B

include H in
theorem ColumnAxis.lines (D₀ : F.FinalDisk Q T Prod.snd)
    (hx : T 0 ∈ W₀) (fr : F.Framed T v) (nz : (T 0).eval (F.scaledRoot v) ≠ 0) :
    ∃ G g u₀ n d b, ∃ (f : D → ℂ), A₀ Prod.snd G g ∧ xp u₀ n d b (G 0).support ∧
      (∀ z : D, z.2 = 0 → f z = E G n z / (T z).eval (F.scaledRoot v)) ∧
      ∀ᶠ r in 𝓕, (∀ z ∈ ball (0:D) r, (T z).eval (F.scaledRoot v) ≠ 0) ∧
        LineWindow Y b₀ J₀ δ T r (Neck.coeff f (E G u₀)) := by
  obtain ⟨G,g,e⟩ := H.diagram.align D₀.hol D₀.axis.hol D₀.axis.zero D₀.axis.dense D₀.axis.project
  obtain ⟨hv,hy⟩ := F.read_trivialization (P := P) e fr
  have hu := H.mem e hx
  obtain ⟨u₀,n,d,b,exp⟩ := col.expand H.dim hu hv
  obtain ⟨C₀,hc,val⟩ := H.coeffs
  have read := e.window (P := P) (q := q) (p := p) (U := U) (C := C₀) col.equation col.regular hu val
  have scope := e.scope (δ := δ) (m := m) H.openSet hx (H.cycle.and H.primitive)
  have rt₀ := F.read_root (P := P) e H.diagram.square H.root v
  exact ⟨G,g,u₀,n,d,b,_,e,exp,read.line_chart hy nz hc rt₀ exp scope⟩

end JSP1045.Prym.WholeCover
#print axioms JSP1045.Prym.WholeCover.ColumnAxis.lines
