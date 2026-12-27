import JSP1045.PrymDivWhole
import JSP1045.PrymNodeAlignment
noncomputable section
set_option maxHeartbeats 320000
namespace JSP1045.Prym.WholeCover
open AlgebraicGeometry CategoryTheory Scheme Filter Topology
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems Analytic
open OAI.AlgebraicGeometry.ZilberPink Jacobi
open Graph
attribute [local implicit_reducible] WholeCover.curve
local notation "D" => ℂ × ℂ
variable {K J : Hall} {X : SchFT K.A} {L : X.X.Line} {s h : X.X.Raw}
    {W : BranchSystem L s h X.π} {u : Pass J K} {C : FreeBase (hallChart J) W.ι}
    (F : WholeCover W u C) {k R : Type} [Field k] [CommRing R]
    {P : SNC k} {A Y : SchFT R} {φ : k →+* R}
    {ρ : Sp R ⟶ Sp C.Y.A} {σ : Sp k ⟶ Sp K.A}
    (j : SFT.Cart ρ Y F.curve) (a : SFT.Cart σ P.bar X)
    (p : Y ⟶ A) (q : SFT.Cart (Sp.map φ) A P.bar)
    (w : (Sp k).pt ℂ) (β : ℂ → (Sp R).pt ℂ) (b : ℂ → (Sp C.Y.A).pt ℂ)

structure AxisDiagram : Prop where
  square : j.hom ≫ F.D.p ≫ F.q = (p.hom ≫ q.hom) ≫ a.hom
  maps : ρ ≫ Sp.map (C.x.ψ.comp u.ψ) = Sp.map φ ≫ σ
  hol : HolAt b 0
  axis : ∀ᶠ t in 𝓝[≠] (0:ℂ), HolAt β t ∧ ρ.pt (β t) = b t ∧ (Sp.map φ).pt (β t) = w

variable {F j a p q w β b} (e : F.AxisDiagram (P := P) j a p q w β b)
    {T : D → F.curve.X.pt ℂ} {τ : D → ℂ} {G : D → P.bar.X.pt ℂ}
    {g : D → Y.X.pt ℂ}

include e in
theorem AxisDiagram.align (hf : HolAt T 0) (ht : HolAt τ 0) (zero : τ 0 = 0)
    (hn : ∃ᶠ z in 𝓝 0, τ z ≠ 0)
    (proj : ∀ᶠ z in 𝓝 0, F.curve.π.pt (T z) = b (τ z)) :
    ∃ G g, Aligned j a (p.hom ≫ q.hom) (F.D.p ≫ F.q) β w T τ G g := by
  have aux : (F.D.p ≫ F.q) ≫ X.π = F.curve.π ≫ Sp.map (C.x.ψ.comp u.ψ) := by
    change _ = (F.D.p ≫ F.p) ≫ _
    rw [Category.assoc,F.pb.w,Category.assoc]
  have cov : (p.hom ≫ q.hom) ≫ P.bar.π = Y.π ≫ Sp.map φ := by
    rw [Category.assoc,q.over,← Category.assoc,p.over]
  exact align_chart j a _ _ cov e.square aux e.maps e.hol.continuousAt hf ht zero hn proj e.axis

end JSP1045.Prym.WholeCover
#print axioms JSP1045.Prym.WholeCover.AxisDiagram.align
