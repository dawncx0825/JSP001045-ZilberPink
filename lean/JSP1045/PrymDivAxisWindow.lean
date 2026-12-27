import JSP1045.PrymDivAxisFacts
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 145000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Scheme Function Set TopologicalSpace Filter _root_.Topology
open OAI.NumberTheory.Transcendence Cell Betti Geo
open Near.Vary
local notation "𝓕" => 𝓝[>] (0:ℝ)
variable {S : Scheme.{0}} {A : SFT S} {L : A.X.Line}
    {Y : Scheme.{0}} {K R : Type} [Field K] [CommRing R]
    {P : SchFT K} {σ : Sp K ⟶ S}
    (a : SFT.Cart σ P A) (d : Y ⟶ A.X) (w : (Sp K).pt ℂ)
    {s : A.X.Raw} {y : Y.Raw} {f : P.X.Raw}
    {U V : TopologicalSpace.Opens P.X} {U₀ V₀ : Set (Y.pt ℂ)}

variable {X Y' : SchFT R} {φ : Sp R ⟶ Sp K}
    (p : Y' ⟶ X) (q : SFT.Cart φ X P) (j : Y'.X ⟶ Y)
    (jover : j ≫ d = p.hom ≫ q.hom ≫ a.hom)

variable [Smooth Y'.π] [Geo.Comparison] [T2Space (S.pt ℂ)]

def WindowReadings (a₁ : (Cell.single Y').HN 1)
    (t : ℝ → R →+* ℂ) (U₀ V₀ : Set (Y.pt ℂ)) (g : Y.pt ℂ → ℂ)
    (A₁ A₂ : (∀ ε, (cochain ℂ (Y'.pt (Sp.pt (t ε)))).E 1) → Prop) : Prop :=
   let Z := fun ε => Y'.pt (Sp.pt (t ε))
   let z := fun ε => rawN Y' (t ε) 1 a₁
   ∃ c b : ∀ ε, (cochain ℂ (Z ε)).E 1, A₁ c ∧ A₂ b ∧
    (∀ ε, (cochain ℂ (Z ε)).cl (c ε) = z ε) ∧
    (∀ ε, (cochain ℂ (Z ε)).cl (b ε) = z ε) ∧
    Border (Z := Z) (fun _ x => j.pt x.val) c b U₀ V₀ g

include jover in
theorem windows_concrete
    (unit : ∀ x ∈ (U ⊓ V : TopologicalSpace.Opens P.X), IsUnit ((a.hom.rawMap s) x))
    (hs : L.Reg s) (hy : (d.lineMap L).Reg y) (hf : P.X.RegOn (U ⊓ V : TopologicalSpace.Opens P.X) f)
    (hu : IsOpen U₀) (hv : IsOpen V₀)
    (l : ∀ z : fixedPart (A := A) d (σ.pt w), z.val ∈ U₀ ↔ (projectPart a d w z).val.support ∈ U)
    (r : ∀ z : fixedPart (A := A) d (σ.pt w), z.val ∈ V₀ ↔ (projectPart a d w z).val.support ∈ V)
    {m n : (omega Y').Raw}
    (a₀ : Patched (od Y') (p.hom ⁻¹ᵁ (q.hom ⁻¹ᵁ U)) (p.hom ⁻¹ᵁ (q.hom ⁻¹ᵁ V)) m n
      (overlap p (q.hom.rawMap (a.hom.rawMap s)) (j.rawMap y) (q.hom.rawMap f)))
    (cocycles : EdgeCocycles a₀)
    (t : ℝ → R →+* ℂ) (coef : ∀ᶠ ε in 𝓕, φ.pt (Sp.pt (t ε)) = w)
    (A₁ A₂ : (∀ ε, (cochain ℂ (Y'.pt (Sp.pt (t ε)))).E 1) → Prop)
    (lift₁ : ∀ {c : ∀ ε, (cochain ℂ (Y'.pt (Sp.pt (t ε)))).E 1}, (∀ ε, (cochain ℂ (Y'.pt (Sp.pt (t ε)))).Cycle (c ε)) →
      (∀ᶠ ε in 𝓕, ∀ x : Y'.pt (Sp.pt (t ε)), j.pt x.val ∈ U₀ →
        LocalPrimitive Y' (Sp.pt (t ε)) (c ε) m x) → A₁ c)
    (lift₂ : ∀ {c : ∀ ε, (cochain ℂ (Y'.pt (Sp.pt (t ε)))).E 1}, (∀ ε, (cochain ℂ (Y'.pt (Sp.pt (t ε)))).Cycle (c ε)) →
      (∀ᶠ ε in 𝓕, ∀ x : Y'.pt (Sp.pt (t ε)), j.pt x.val ∈ V₀ →
        LocalPrimitive Y' (Sp.pt (t ε)) (c ε) n x) → A₂ c) :
    WindowReadings (Y' := Y') j a₀.realizedN t U₀ V₀ (crossingValue a d w s y f) A₁ A₂ :=
  window_marked a d w p q j jover unit hs hy hf hu hv l r a₀ cocycles t coef A₁ A₂ lift₁ lift₂

end JSP1045.Prym.Graph

namespace JSP1045.Prym.WholeCover
open AlgebraicGeometry CategoryTheory Scheme Filter Topology
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems Analytic
open OAI.AlgebraicGeometry.ZilberPink Jacobi
open Graph Near.Vary Cell
local notation "D" => ℂ × ℂ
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


variable [Smooth Y.π] [Geo.Comparison]
    {e : CechPair P U V}
    {E : Repaired e (a.hom.lineMap L) (a.hom.rawMap s) f₀ v}
    (B : Written q t c p y E)
    {U₀ V₀ : Set (F.curve.X.pt ℂ)}

private theorem read_windows_real (B : Written q t c p (j.hom.rawMap F.D.y) E) (cocycles : EdgeCocycles B.patch)
    (diagram : F.AxisDiagram (P := P) j a p q w β (fun z => Q (z,1)))
    (coeffs : ∃ C₀ : ι → ℂ → ℂ, (∀ i, AnalyticAt ℂ (C₀ i) 0) ∧
      ∀ᶠ u in 𝓝[≠] (0:ℂ), γ u t = u ∧ ∀ i, γ u (c i) = C₀ i u)
    (dim : ∀ z, P.U.π.rdim z = 1)
    (rel : ∀ z, Y.π.rdim z = 1)
    (unit : ∀ x ∈ (U ⊓ V : TopologicalSpace.Opens P.bar.X), IsUnit ((a.hom.rawMap s) x))
    (hs : L.Reg s)
    (hu : IsOpen U₀) (hv : IsOpen V₀)
    (du : Set.MapsTo F.totalFlip U₀ U₀) (dv : Set.MapsTo F.totalFlip V₀ V₀)
    (vu : ∀ z : fixedPart (A := X) (F.D.p ≫ F.q) (σ.pt w),
      z.val ∈ U₀ ↔ (projectPart a (F.D.p ≫ F.q) w z).val.support ∈ U)
    (vv : ∀ z : fixedPart (A := X) (F.D.p ≫ F.q) (σ.pt w),
      z.val ∈ V₀ ↔ (projectPart a (F.D.p ≫ F.q) w z).val.support ∈ V) :
    WindowReadings (Y' := Y) j.hom B.patch.realizedN (fun ε => γ ((ε:ℂ)^2)) U₀ V₀
      (crossingValue a (F.D.p ≫ F.q) w s F.D.y e.f)
      (F.ColumnAxis j a p q w β Q B.leftColumn U₀)
      (F.ColumnAxis j a p q w β Q B.rightColumn V₀) := by
  exact windows_concrete a (F.D.p ≫ F.q) w p q j.hom
    (diagram_square F j a p q w γ Q diagram) unit hs (rootRegular F) (P.bar.X.regOn_𝒪.mp e.reg) hu hv vu vv B.patch cocycles
    (fun ε => γ ((ε:ℂ)^2)) (axis_at_time F j a p q w γ Q diagram)
    (F.ColumnAxis j a p q w β Q B.leftColumn U₀)
    (F.ColumnAxis j a p q w β Q B.rightColumn V₀)
    (fun {_} => one_window F j a p q w γ Q diagram rfl coeffs dim rel hu du vu B.leftColumn)
    (fun {_} => one_window F j a p q w γ Q diagram rfl coeffs dim rel hv dv vv B.rightColumn)

theorem read_windows (cocycles : EdgeCocycles B.patch)
    (diagram : F.AxisDiagram (P := P) j a p q w β (fun z => Q (z,1)))
    (root : j.hom.rawMap F.D.y = y)
    (coeffs : ∃ C₀ : ι → ℂ → ℂ, (∀ i, AnalyticAt ℂ (C₀ i) 0) ∧
      ∀ᶠ u in 𝓝[≠] (0:ℂ), γ u t = u ∧ ∀ i, γ u (c i) = C₀ i u)
    (dim : ∀ z, P.U.π.rdim z = 1)
    (rel : ∀ z, Y.π.rdim z = 1)
    (unit : ∀ x ∈ (U ⊓ V : TopologicalSpace.Opens P.bar.X), IsUnit ((a.hom.rawMap s) x))
    (hs : L.Reg s)
    (hu : IsOpen U₀) (hv : IsOpen V₀)
    (du : Set.MapsTo F.totalFlip U₀ U₀) (dv : Set.MapsTo F.totalFlip V₀ V₀)
    (vu : ∀ z : fixedPart (A := X) (F.D.p ≫ F.q) (σ.pt w),
      z.val ∈ U₀ ↔ (projectPart a (F.D.p ≫ F.q) w z).val.support ∈ U)
    (vv : ∀ z : fixedPart (A := X) (F.D.p ≫ F.q) (σ.pt w),
      z.val ∈ V₀ ↔ (projectPart a (F.D.p ≫ F.q) w z).val.support ∈ V) :
    WindowReadings (Y' := Y) j.hom B.patch.realizedN (fun ε => γ ((ε:ℂ)^2)) U₀ V₀
      (crossingValue a (F.D.p ≫ F.q) w s F.D.y e.f)
      (F.ColumnAxis j a p q w β Q B.leftColumn U₀)
      (F.ColumnAxis j a p q w β Q B.rightColumn V₀) := by
  subst y
  exact read_windows_real F j a p q w γ Q B cocycles diagram coeffs dim rel unit hs hu hv du dv vu vv

end JSP1045.Prym.WholeCover
#print axioms JSP1045.Prym.WholeCover.read_windows
end






