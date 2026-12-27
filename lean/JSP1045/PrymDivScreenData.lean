import JSP1045.PrymDivAxisPieces
import JSP1045.PrymDivAttach
import JSP1045.PrymDivTable
import JSP1045.PrymDivEventual
import JSP1045.PrymNodeColumnSlow

/-! Use the same two cochain representatives on all sufficiently small
pieces of the positive ray, before choosing any of the test loops. -/
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 145000
namespace JSP1045.Prym.WholeCover
open AlgebraicGeometry CategoryTheory Scheme Filter Topology
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems Analytic
open OAI.AlgebraicGeometry.ZilberPink Jacobi
open Graph Near.Vary Cell Matrix
variable {K J : Hall} {X : SchFT K.A} {L : X.X.Line} {s h : X.X.Raw}
    {W : BranchSystem L s h X.π} {u : Pass J K} {C : FreeBase (hallChart J) W.ι}
    (F : WholeCover W u C) {k R : Type} [Field k] [CommRing R]
    {P : SNC k} {A Y : SchFT R} {φ : k →+* R}
    {ρ : Sp R ⟶ Sp C.Y.A} {σ : Sp k ⟶ Sp K.A}
    (j : SFT.Cart ρ Y F.curve) (a : SFT.Cart σ P.bar X)
    (p : Y ⟶ A) (q : SFT.Cart (Sp.map φ) A P.bar)
    (w : (Sp k).pt ℂ) (γ : ℂ → R →+* ℂ)
set_option quotPrecheck false
local notation "β" => (fun u => Sp.pt (γ u))
open OAI.NumberTheory.Transcendence LogFam LogSch Betti
open TopologicalSpace
open scoped unitInterval
attribute [local implicit_reducible] WholeCover.curve
local notation "𝓕" => 𝓝[>] (0:ℝ)
local notation "Z₀" => fun ε : ℝ => Y.pt (Sp.pt (γ ((ε:ℂ)^2)))
variable (Q : ℂ × I → (Sp C.Y.A).pt ℂ) {ι : Type} [Fintype ι]
    {t : R} {c : ι → R} {y : Y.X.Raw} {U : TopologicalSpace.Opens P.bar.X}
    {V : TopologicalSpace.Opens P.bar.X} {f₀ : P.bar.X.Raw} {v : ι → P.bar.X.Raw}


open OAI.AlgebraicGeometry.ZilberPink.Coefficients
variable {H : Hall} {T : SchFT H.A} {l : T ⟶ T} {n : ℕ}
    {D₀ : Coeff H (Fin n)} {σ₀ : H.A →+* R} {t₀ : Sp H.A ⟶ Sp C.Y.A}
    (M : AntiMarking T l D₀.toArithmeticSystem)
    (b : SFT.Cart (Sp.map σ₀) Y T) (c₁ : SFT.Cart t₀ T F.curve)
    (s₀ : ℝ → H.Mark)
    (U₀ V₀ : Set (F.curve.X.pt ℂ))

local notation "J₁" => fun (ε : ℝ) (x : Z₀ ε) => j.hom.pt (Subtype.val x)

variable {d : CechPair P (leftOpen P) V}
    (B : Entry P q t c p y b M d (a.hom.lineMap L) (a.hom.rawMap s) f₀ v)

local notation "beam" => (fun ε : ℝ => (D₀.P (s₀ ε)).val *ᵥ (γ ((ε:ℂ)^2) ∘ B.vector))

def AppliesOver : Prop :=
  ∃ δ δ' : ∀ ε, (cochain ℂ (Z₀ ε)).E 1,
    ∃ z : ∀ ε, cohom ℂ (Z₀ ε) 1,
    F.ColumnAxis j a p q w β Q B.form.leftColumn U₀ δ ∧
    F.ColumnAxis j a p q w β Q B.form.rightColumn V₀ δ' ∧
    (∀ ε, (cochain ℂ (Z₀ ε)).cl (δ ε) = z ε) ∧
    (∀ ε, (cochain ℂ (Z₀ ε)).cl (δ' ε) = z ε) ∧
    Border (Z := Z₀) J₁ δ δ' U₀ V₀ (crossingValue a (F.D.p ≫ F.q) w s F.D.y d.f) ∧
    ∀ (G : Near.Vary.Loop F.totalTime F.curve.π.pt Q) (g : ℝ → ℂ),
      M.AlongLoop c₁ G s₀ beam g →
      AntiReading (Z := Z₀) J₁ z G F.totalFlip
        (fun z => congrArg (Near.time C) (F.same_base z)) F.same_base g

variable {F j a p q w γ Q M b c₁ s₀ U₀ V₀ B}

theorem AppliesOver.controlled [Smooth Y.π]
    (D : F.AppliesOver j a p q w γ Q M b c₁ s₀ U₀ V₀ B) :
    ∀ᶠ kit in F.smallKits Q, ∀ G : Near.Vary.Loop F.totalTime F.curve.π.pt Q,
      (G.Located kit U₀ V₀ ∨ G.Located kit V₀ U₀) →
      ∀ h, M.AlongLoop c₁ G s₀ beam h → Neck.Slow h := by
  obtain ⟨δ,δ',z,left,right,cl,cl',step,read⟩ := D
  filter_upwards [left.slow_test.eventual,right.slow_test.eventual] with kit u v G h g r
  exact (read G g r).slow h step left.stable right.stable
    (left.cycle.mono fun ε h => ⟨h,cl ε⟩) (right.cycle.mono fun ε h => ⟨h,cl' ε⟩) u v

end JSP1045.Prym.WholeCover
#print axioms JSP1045.Prym.WholeCover.AppliesOver.controlled






