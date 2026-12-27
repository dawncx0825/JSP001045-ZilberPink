import JSP1045.PrymNodeAxisDiagram
import JSP1045.PrymNodeColumn
import JSP1045.PrymNodeInWindow
import JSP1045.PrymDivGluePeriod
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

structure ColumnAxis (col : LocalColumn P (a.hom.lineMap L) (a.hom.rawMap s) U q t c p y m l)
    (W₀ : Set (F.curve.X.pt ℂ)) (δ : ∀ ε : ℝ, (cochain ℂ (Y.π.An (β ((ε:ℂ)^2)))).E 1) : Prop where
  diagram : F.AxisDiagram (P := P) j a p q w β (fun z => Q (z,1))
  root : j.hom.rawMap F.D.y = y
  coeffs : ∃ C₀ : ι → ℂ → ℂ, (∀ i, AnalyticAt ℂ (C₀ i) 0) ∧
    ∀ᶠ u in 𝓝[≠] (0:ℂ), (β u).toRingHom t = u ∧ ∀ i, (β u).toRingHom (c i) = C₀ i u
  dim : ∀ z, P.U.π.rdim z = 1
  rel : ∀ z, Y.π.rdim z = 1
  openSet : IsOpen W₀
  stable : Set.MapsTo F.totalFlip W₀ W₀
  view : ∀ z : fixedPart (A := X) (F.D.p ≫ F.q) (σ.pt w),
    z.val ∈ W₀ ↔ (projectPart a (F.D.p ≫ F.q) w z).val.support ∈ U
  cycle : ∀ᶠ ε : ℝ in 𝓕, (cochain ℂ (𝒵 ε)).Cycle (δ ε)
  primitive : ∀ᶠ ε : ℝ in 𝓕, ∀ x : 𝒵 ε, j.hom.pt x.val ∈ W₀ →
    LocalPrimitive Y (β ((ε:ℂ)^2)) (δ ε) m x

variable {F j a p q w β Q} {col : LocalColumn P (a.hom.lineMap L) (a.hom.rawMap s) U q t c p y m l}
    {W₀ : Set (F.curve.X.pt ℂ)} {δ : ∀ ε : ℝ, (cochain ℂ (Y.π.An (β ((ε:ℂ)^2)))).E 1}
    (H : F.ColumnAxis j a p q w β Q col W₀ δ)
    {T : D → F.curve.X.pt ℂ} {τ : D → ℂ} {G : D → P.bar.X.pt ℂ}
    {g : D → Y.X.pt ℂ}
    (e : Aligned j a (p.hom ≫ q.hom) (F.D.p ≫ F.q) β w T τ G g)

include H e in
theorem ColumnAxis.mem (hx : T 0 ∈ W₀) : (G 0).support ∈ U := by
  have eq := e.compare.self_of_nhds
  have b := e.base.self_of_nhds
  have h : T 0 ∈ fixedPart (A := X) (F.D.p ≫ F.q) (σ.pt w) := by
    change X.π.pt ((F.D.p ≫ F.q).pt (T 0)) = σ.pt w
    rw [← eq,← pt.pt_comp,a.over,pt.pt_comp,b]
  have t := (H.view ⟨_,h⟩).mp hx
  have k : (projectPart a (F.D.p ≫ F.q) w ⟨_,h⟩).val = G 0 :=
    a.pb.pt_ext ((projectPart_eq a _ w ⟨_,h⟩).trans eq.symm)
      ((projectPart a _ w ⟨_,h⟩).property.trans b.symm)
  rw [← k]
  exact t

end JSP1045.Prym.WholeCover
#print axioms JSP1045.Prym.WholeCover.ColumnAxis.mem
