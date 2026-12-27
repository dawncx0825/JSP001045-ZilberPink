import JSP1045.PrymNodeColumnLine
import JSP1045.PrymNodeColumnNeck
import JSP1045.PrymNodeTwoDisks
import JSP1045.PrymNodeSlowChart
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
theorem ColumnAxis.slow_test [Smooth Y.π] :
    F.Realized Q (slowTest (Z := 𝒵) J₀ δ H.cycle W₀) := by
  refine F.realized_of_final H.stable ?_ ?_
  · intro T v d hx fr nz
    obtain ⟨_,_,_,_,_,_,_,_,_,_,line⟩ := H.lines d hx fr nz
    exact line.mono fun _ h => h.2.slow_test
  · intro T v k d hx fr swap
    obtain ⟨_,_,_,_,_,_,_,_,_,neck⟩ := H.necks d hx fr swap
    exact neck.mono fun _ h => h.slow_test

end JSP1045.Prym.WholeCover
#print axioms JSP1045.Prym.WholeCover.ColumnAxis.slow_test
