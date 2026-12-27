import JSP1045.PrymNodeSignTest
import JSP1045.PrymNodeCentralDisk
import JSP1045.PrymNodeSeenTest
import JSP1045.PrymDivChord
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
    {ρ : Sp R ⟶ Sp C.Y.A} {σ₁ : Sp k ⟶ Sp K.A}
    (j : SFT.Cart ρ Y F.curve) (a : SFT.Cart σ₁ P.bar X)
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
variable {B : Type} [TopologicalSpace B]
    {i : B → F.curve.X.pt ℂ} {a₀ : (cochain ℂ B).E 1}
local notation "S₀" => a.hom.rawMap v * a.hom.rawMap s
local notation "pass" => Seen (Z := 𝒵) J₀ δ i a₀

def CentralReader (F : WholeCover W u C) (j : SFT.Cart ρ Y F.curve)
    (a : SFT.Cart σ₁ P.bar X) (p : Y ⟶ A) (q : SFT.Cart (Sp.map φ) A P.bar)
    (w : (Sp k).pt ℂ) (β : ℂ → (Sp R).pt ℂ)
    (col : LocalColumn P (a.hom.lineMap L) (a.hom.rawMap s) U q t c p y m l)
    (W₀ : Set (F.curve.X.pt ℂ)) (δ : ∀ ε : ℝ, (cochain ℂ (Y.π.An (β ((ε:ℂ)^2)))).E 1)
    (i : B → F.curve.X.pt ℂ) (a₀ : (cochain ℂ B).E 1) : Prop :=
  ∀ {T : D → F.curve.X.pt ℂ} {τ G g} {v : X.X.Raw} {u₀ n d b},
    Aligned j a (p.hom ≫ q.hom) (F.D.p ≫ F.q) β w T τ G g →
    T 0 ∈ W₀ → F.Framed T v → (∀ᶠ z in 𝓝 (0:D), z.2 = 0 → F.totalTime (T z) = 0) →
    Expansion P (a.hom.rawMap v) col.A col.H col.B u₀ n d b (G 0).support →
    ∃ r, ∀ᶠ R in 𝓕,
      CentralDisk (fun z => (T z).eval (F.scaledRoot v))
        (E G (a.hom.rawMap v * a.hom.rawMap s)) (E G n) (E G r) R ∧
      ReadsChord (Seen (Z := fun ε : ℝ => Y.π.An (β ((ε:ℂ)^2))) (fun _ x => j.hom.pt x.val) δ i a₀)
        (fun ε : ℝ => Y.π.An (β ((ε:ℂ)^2))) (fun _ x => j.hom.pt x.val) δ T (fun z => (T z).eval (F.scaledRoot v))
        (E G (a.hom.rawMap v * a.hom.rawMap s)) (Neck.coeff (E G r) (E G u₀)) R

include H in
theorem ColumnAxis.trace_test [Smooth Y.π] (ha : (cochain ℂ B).Cycle a₀)
    (inj : Function.Injective i) (read : CentralReader F j a p q w β col W₀ δ i a₀) :
    F.Realized Q (seenTest (Z := 𝒵) J₀ δ i a₀ H.cycle ha W₀) := by
  refine F.realized_of_final H.stable ?_ ?_
  · intro T v d hx fr nz
    obtain ⟨G,g,u₀,n,r,b,f,e,xp₀,eq,line⟩ := H.lines d hx fr nz
    obtain ⟨r',ready⟩ := read e hx fr d.central xp₀
    filter_upwards [line,ready] with R h h'
    exact h.2.test h'.1 h.1 eq h'.2
  · intro T v k d hx fr swap
    obtain ⟨G,g,u₀,n,r,b,C₀,e,xp₀,neck⟩ := H.necks d hx fr swap
    obtain ⟨r',ready⟩ := read e hx fr.frame d.central xp₀
    filter_upwards [neck,ready,shrink_disk fr.root] with R h h' root
    exact h.test h'.1 fr.unit root h'.2 fun _ eq lim =>
      Seen.circle inj ha (fun t => (eq t).trans (eq 0).symm) lim

end JSP1045.Prym.WholeCover
#print axioms JSP1045.Prym.WholeCover.ColumnAxis.trace_test
