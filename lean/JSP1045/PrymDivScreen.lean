import JSP1045.PrymDivScreenData
import JSP1045.PrymDivAxisWindow
import JSP1045.PrymDivAttach
import JSP1045.PrymDivTable
import JSP1045.PrymDivEventual
import JSP1045.PrymNodeColumnSlow

/-! Use the same two cochain representatives on all sufficiently small
pieces of the positive ray, before choosing any of the test loops. -/
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 205000
namespace JSP1045.Prym.WholeCover
open AlgebraicGeometry CategoryTheory Scheme Filter Topology
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems Analytic
open OAI.AlgebraicGeometry.ZilberPink Jacobi
open Graph Near.Vary Cell Matrix
open OAI.NumberTheory.Transcendence Betti
section
variable {R : Type} [CommRing R] {Y : SchFT R} {X : Scheme.{0}}
    (j : Y.X ⟶ X) (t : ℝ → R →+* ℂ) (U V : Set (X.pt ℂ)) (g : X.pt ℂ → ℂ)
    (A₁ A₂ : (∀ ε, (cochain ℂ (Y.pt (Sp.pt (t ε)))).E 1) → Prop)
    (H : (∀ ε, cohom ℂ (Y.pt (Sp.pt (t ε))) 1) → Prop)

private def TracksZ : Prop :=
  let Z := fun ε => Y.pt (Sp.pt (t ε))
  ∃ c b : ∀ ε, (cochain ℂ (Z ε)).E 1,
    ∃ z : ∀ ε, cohom ℂ (Z ε) 1, A₁ c ∧ A₂ b ∧
    (∀ ε, (cochain ℂ (Z ε)).cl (c ε) = z ε) ∧
    (∀ ε, (cochain ℂ (Z ε)).cl (b ε) = z ε) ∧
    Border (Z := Z) (fun _ x => j.pt x.val) c b U V g ∧ H z

private theorem track_marks (z : (Cell.single Y).HN 1)
    (wins : WindowReadings (Y' := Y) j z t U V g A₁ A₂)
    (h : H (fun ε => rawN Y (t ε) 1 z)) :
    TracksZ (Y := Y) j t U V g A₁ A₂ H := by
  obtain ⟨a,b,ha,hb,ca,cb,k⟩ := wins
  exact ⟨a,b,fun ε => rawN Y (t ε) 1 z,ha,hb,ca,cb,k,h⟩

end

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

private theorem covered
    (e : j.hom = b.hom ≫ c₁.hom) (deck : c₁.Comm c₁ l F.flip)
    (restrict : ∀ᶠ ε : ℝ in 𝓕, (γ ((ε:ℂ)^2)).comp σ₀ = H.eval (s₀ ε))
    (z : (Cell.single Y).HN 1)
    (read : Measured b z B.vector M)
    (wins : WindowReadings (Y' := Y) j.hom z (fun ε => γ ((ε:ℂ)^2)) U₀ V₀
      (crossingValue a (F.D.p ≫ F.q) w s F.D.y d.f)
      (F.ColumnAxis j a p q w β Q B.form.leftColumn U₀)
      (F.ColumnAxis j a p q w β Q B.form.rightColumn V₀)) :
    F.AppliesOver j a p q w γ Q M b c₁ s₀ U₀ V₀ B := by
  exact track_marks (Y := Y) j.hom (fun ε : ℝ => γ ((ε:ℂ)^2)) U₀ V₀
    (crossingValue a (F.D.p ≫ F.q) w s F.D.y d.f)
    (F.ColumnAxis j a p q w β Q B.form.leftColumn U₀)
    (F.ColumnAxis j a p q w β Q B.form.rightColumn V₀)
    (fun z' => ∀ (G : Near.Vary.Loop F.totalTime F.curve.π.pt Q) (g : ℝ → ℂ),
      M.AlongLoop c₁ G s₀ beam g →
      AntiReading (Z := Z₀) J₁ z' G F.totalFlip
        (fun z => congrArg (Near.time C) (F.same_base z)) F.same_base g)
    z wins (F.read_measured j (fun ε : ℝ => γ ((ε:ℂ)^2)) Q M b c₁ e deck s₀ restrict z B.vector read)

theorem applies_over [Smooth Y.π] [Geo.Comparison] (cocycles : EdgeCocycles B.form.patch)
    (e : j.hom = b.hom ≫ c₁.hom) (deck : c₁.Comm c₁ l F.flip)
    (restrict : ∀ᶠ ε : ℝ in 𝓕, (γ ((ε:ℂ)^2)).comp σ₀ = H.eval (s₀ ε))
    (diagram : F.AxisDiagram (P := P) j a p q w β (fun z => Q (z,1)))
    (root : j.hom.rawMap F.D.y = y)
    (coeffs : ∃ C₀ : ι → ℂ → ℂ, (∀ i, AnalyticAt ℂ (C₀ i) 0) ∧
      ∀ᶠ u in 𝓝[≠] (0:ℂ), γ u t = u ∧ ∀ i, γ u (c i) = C₀ i u)
    (dim : ∀ z, P.U.π.rdim z = 1)
    (rel : ∀ z, Y.π.rdim z = 1)
    (unit : ∀ x ∈ (leftOpen P ⊓ V : TopologicalSpace.Opens P.bar.X), IsUnit ((a.hom.rawMap s) x))
    (hs : L.Reg s)
    (hu : IsOpen U₀) (hv : IsOpen V₀)
    (du : Set.MapsTo F.totalFlip U₀ U₀) (dv : Set.MapsTo F.totalFlip V₀ V₀)
    (window : ∀ z (x : P.bar.pt w), (F.D.p ≫ F.q).pt z = a.hom.pt x.val →
      (z ∈ U₀ ↔ x.val.support ∈ leftOpen P) ∧ (z ∈ V₀ ↔ x.val.support ∈ V)) :
    F.AppliesOver j a p q w γ Q M b c₁ s₀ U₀ V₀ B := by
  refine covered F j a p q w γ Q M b c₁ s₀ U₀ V₀ B e deck restrict _ B.read ?_
  exact
    F.read_windows j a p q w γ Q B.form cocycles diagram root coeffs dim rel unit hs hu hv du dv
      (fun z => (window z.val _ (projectPart_eq a (F.D.p ≫ F.q) w z).symm).1)
      (fun z => (window z.val _ (projectPart_eq a (F.D.p ≫ F.q) w z).symm).2)

end JSP1045.Prym.WholeCover
#print axioms JSP1045.Prym.WholeCover.applies_over
end

