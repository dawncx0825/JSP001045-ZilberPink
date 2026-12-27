import JSP1045.PrymDivAlong
import JSP1045.PrymNodeColumnAxis

/-! Measuring the same anti-invariant normalized column through
either the original or the specialized Cartesian square. -/
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 145000
namespace JSP1045.Prym.WholeCover
open AlgebraicGeometry CategoryTheory Scheme Filter Topology
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems Analytic
open OAI.AlgebraicGeometry.ZilberPink Jacobi
open Graph Near.Vary Cell Matrix
open OAI.NumberTheory.Transcendence Betti
private lemma cartReading {H A : Type} [CommRing H] [CommRing A] {Y : SchFT A} {T : SchFT H}
    {S : Scheme.{0}} {D : SFT S} {p : C(D.X.pt ℂ,ℂ)} {q : ℂ × unitInterval → S.pt ℂ}
    {G : Near.Vary.Loop p D.π.pt q} {d : C(D.X.pt ℂ,D.X.pt ℂ)}
    {hd : ∀ x, p (d x) = p x} {hb : ∀ x, D.π.pt (d x) = D.π.pt x}
    {t : ℝ → A →+* ℂ} {f : ℝ → ℂ}
    {j : Y.X ⟶ D.X} {c : T.X ⟶ D.X} {b : Y.X ⟶ T.X}
    {z : ∀ ε, cohom ℂ (Y.pt (Sp.pt (t ε))) 1}
    (e : j = b ≫ c)
    (h : AntiReading (Z := fun ε => Y.pt (Sp.pt (t ε)))
      (fun _ x => c.pt (b.pt x.val)) z G d hd hb f) :
    AntiReading (Z := fun ε => Y.pt (Sp.pt (t ε)))
      (fun _ x => j.pt x.val) z G d hd hb f := by
  subst j
  simp only [pt.pt_comp]
  exact h


variable {K J : Hall} {X : SchFT K.A} {L : X.X.Line} {s h : X.X.Raw}
    {W : BranchSystem L s h X.π} {u : Pass J K} {C : FreeBase (hallChart J) W.ι}
    (F : WholeCover W u C) {k R : Type} [Field k] [CommRing R]
    {P : SNC k} {A Y : SchFT R} {φ : k →+* R}
    {ρ : Sp R ⟶ Sp C.Y.A} {σ : Sp k ⟶ Sp K.A}
    (j : SFT.Cart ρ Y F.curve) (a : SFT.Cart σ P.bar X)
    (p : Y ⟶ A) (q : SFT.Cart (Sp.map φ) A P.bar)
    (w : (Sp k).pt ℂ) (γ : ℝ → R →+* ℂ)
set_option quotPrecheck false

open OAI.NumberTheory.Transcendence LogFam LogSch Betti
open TopologicalSpace
open scoped unitInterval

local notation "𝓕" => 𝓝[>] (0:ℝ)
local notation "Z₀" => fun ε : ℝ => Y.pt (Sp.pt (γ ε))
variable (Q : ℂ × I → (Sp C.Y.A).pt ℂ) {ι : Type} [Fintype ι]
    {t : R} {c : ι → R} {y : Y.X.Raw} {U : TopologicalSpace.Opens P.bar.X}
    {V : TopologicalSpace.Opens P.bar.X} {f₀ : P.bar.X.Raw} {v : ι → P.bar.X.Raw}


open OAI.AlgebraicGeometry.ZilberPink.Coefficients
variable {H : Hall} {T : SchFT H.A} {l : T ⟶ T} {n : ℕ}
    {D₀ : Coeff H (Fin n)} {σ₀ : H.A →+* R} {t₀ : Sp H.A ⟶ Sp C.Y.A}
    (M : AntiMarking T l D₀.toArithmeticSystem)
    (b : SFT.Cart (Sp.map σ₀) Y T) (c₁ : SFT.Cart t₀ T F.curve)
    (e : j.hom = b.hom ≫ c₁.hom) (deck : c₁.Comm c₁ l F.flip)
    (s₀ : ℝ → H.Mark)
    (restrict : ∀ᶠ ε in 𝓕, (γ ε).comp σ₀ = H.eval (s₀ ε))

include e deck restrict in
theorem read_measured
    (z : (Cell.single Y).HN 1) (u₀ : Fin n → R)
    (read : Measured b z u₀ M)
    (G : Near.Vary.Loop F.totalTime F.curve.π.pt Q)
    (g : ℝ → ℂ)
    (val : M.AlongLoop c₁ G s₀
      (fun ε => (D₀.P (s₀ ε)).val *ᵥ (γ ε ∘ u₀)) g) :
    AntiReading (Z := Z₀) (fun _ x => j.hom.pt x.val)
      (fun ε => rawN Y (γ ε) 1 z) G F.totalFlip
      (fun z => congrArg (Near.time C) (F.same_base z)) F.same_base g := by
  have hc : ∀ x, c₁.hom.pt (l.hom.pt x) = F.totalFlip (c₁.hom.pt x) :=
    fun x => (pt.pt_comp l.hom c₁.hom x).symm.trans
      ((congrArg (fun m : T.X ⟶ F.curve.X => m.pt x) deck.eq).trans (pt.pt_comp ..))
  have h := Measured.along (fun z => congrArg (Near.time C) (F.same_base z))
    F.same_base read restrict hc val
  exact cartReading (t := γ) (D := F.curve) (Y := Y) (T := T) (c := c₁.hom) (b := b.hom) (j := j.hom) e h

end JSP1045.Prym.WholeCover
#print axioms JSP1045.Prym.WholeCover.read_measured




