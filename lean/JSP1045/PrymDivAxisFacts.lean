import JSP1045.PrymDivAxisPieces

set_option linter.unusedSectionVars false
/-! Apply the two-window comparison to the same differential that
defines the generic vector of periods. -/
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

include jover in
theorem window_marked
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
    let Z := fun ε => Y'.pt (Sp.pt (t ε))
    let z := fun ε => rawN Y' (t ε) 1 a₀.realizedN
    ∃ c b : ∀ ε, (cochain ℂ (Z ε)).E 1, A₁ c ∧ A₂ b ∧
      (∀ ε, (cochain ℂ (Z ε)).cl (c ε) = z ε) ∧
      (∀ ε, (cochain ℂ (Z ε)).cl (b ε) = z ε) ∧
      Border (Z := Z) (fun _ x => j.pt x.val) c b U₀ V₀ (crossingValue a d w s y f) := by
  obtain ⟨c,b,u,v,m₁,m₂,r⟩ := window_cocycles a d w p q j jover unit hs hy hf hu hv l r
    a₀ cocycles t coef
  exact ⟨c,b,lift₁ (fun ε => (u ε).1) m₁,lift₂ (fun ε => (v ε).1) m₂,
    fun ε => (u ε).2,fun ε => (v ε).2,r⟩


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

theorem rootRegular : ((F.D.p ≫ F.q).lineMap L).Reg F.D.y := by
  rw [Scheme.Hom.comp_lineMap]
  exact F.D.universal.reg

theorem one_window
    (diagram : F.AxisDiagram (P := P) j a p q w β (fun z => Q (z,1)))
    (root : j.hom.rawMap F.D.y = y)
    (coeffs : ∃ C₀ : ι → ℂ → ℂ, (∀ i, AnalyticAt ℂ (C₀ i) 0) ∧
      ∀ᶠ u in 𝓝[≠] (0:ℂ), γ u t = u ∧ ∀ i, γ u (c i) = C₀ i u)
    (dim : ∀ z, P.U.π.rdim z = 1)
    (rel : ∀ z, Y.π.rdim z = 1)
    (hu : IsOpen U₀)
    (du : Set.MapsTo F.totalFlip U₀ U₀)
    (vu : ∀ z : fixedPart (A := X) (F.D.p ≫ F.q) (σ.pt w),
      z.val ∈ U₀ ↔ (projectPart a (F.D.p ≫ F.q) w z).val.support ∈ U)
    {m : (omega Y).Raw} {l : (logOmega P).Raw}
    (col : LocalColumn P (a.hom.lineMap L) (a.hom.rawMap s) U q t c p y m l)
    {δ : ∀ ε, (cochain ℂ (Z₀ ε)).E 1}
    (k : ∀ ε, (cochain ℂ (Z₀ ε)).Cycle (δ ε))
    (r : ∀ᶠ ε in 𝓕, ∀ x : Z₀ ε, j.hom.pt x.val ∈ U₀ →
      LocalPrimitive Y (Sp.pt (γ ((ε:ℂ)^2))) (δ ε) m x) :
    F.ColumnAxis j a p q w β Q col U₀ δ := by
  refine ⟨diagram,root,?_,dim,rel,hu,du,vu,Eventually.of_forall k,r⟩
  simpa only [Sp.toRingHom_pt] using coeffs

theorem axis_at_time
    (diagram : F.AxisDiagram (P := P) j a p q w β (fun z => Q (z,1))) :
    ∀ᶠ ε : ℝ in 𝓕, (Sp.map φ).pt (Sp.pt (γ ((ε:ℂ)^2))) = w :=
  (squared_time.eventually diagram.axis).mono fun _ h => h.2.2

theorem diagram_square
    (diagram : F.AxisDiagram (P := P) j a p q w β (fun z => Q (z,1))) :
    j.hom ≫ F.D.p ≫ F.q = p.hom ≫ q.hom ≫ a.hom :=
  diagram.square.trans (Category.assoc ..)

end JSP1045.Prym.WholeCover
#print axioms JSP1045.Prym.WholeCover.diagram_square
#print axioms JSP1045.Prym.WholeCover.one_window
#print axioms JSP1045.Prym.Graph.window_marked
end

