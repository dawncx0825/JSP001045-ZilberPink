import JSP1045.PrymNodeRealize
import JSP1045.PrymNodePairFrame
import JSP1045.PrymNodeAlignment

/-! Descend the inverse frame of the whole cover to the punctured
family and the constant fibre at once. -/
noncomputable section
set_option maxHeartbeats 320000
namespace JSP1045.Prym.WholeCover
open AlgebraicGeometry CategoryTheory Scheme Filter Topology
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems Analytic
open OAI.AlgebraicGeometry.ZilberPink Jacobi
open Graph Neck
attribute [local implicit_reducible] WholeCover.curve
local notation "D" => ℂ × ℂ
variable {K J : Hall} {X : SchFT K.A} {L : X.X.Line} {s h : X.X.Raw}
    {W : BranchSystem L s h X.π} {u : Pass J K} {C : FreeBase (hallChart J) W.ι}
    (F : WholeCover W u C) {k R : Type} [Field k] [CommRing R]
    {P : SNC k} {A Y : SchFT R} {φ : k →+* R}
    {ρ : Sp R ⟶ Sp C.Y.A} {σ : Sp k ⟶ Sp K.A}
    {j : SFT.Cart ρ Y F.curve} {a : SFT.Cart σ P.bar X}
    {p : Y ⟶ A} {q : SFT.Cart (Sp.map φ) A P.bar}
    {w : (Sp k).pt ℂ} {β : ℂ → (Sp R).pt ℂ}
    {T : D → F.D.Y.pt ℂ} {τ : D → ℂ} {G : D → P.bar.X.pt ℂ}
    {g : D → Y.X.pt ℂ} {v : X.X.Raw} {y : Y.X.Raw}
    (e : Aligned j a (p.hom ≫ q.hom) (F.D.p ≫ F.q) β w T τ G g)
local notation "Yv" => p.hom.rawMap (q.hom.rawMap (a.hom.rawMap v)) * y

include e in
lemma read_root (sq : j.hom ≫ F.D.p ≫ F.q = (p.hom ≫ q.hom) ≫ a.hom)
    (ey : j.hom.rawMap F.D.y = y) (v : X.X.Raw) :
    ∀ᶠ z in 𝓝 (0:D), τ z ≠ 0 → (T z).eval (F.scaledRoot v) =
      (g z).eval (p.hom.rawMap (q.hom.rawMap (a.hom.rawMap v)) * y) := by
  filter_upwards [e.project] with z hz nz
  rw [← (hz nz).2.1,F.realize_root sq ey,Hom.comp_rawMap,RingHom.comp_apply]

include e in
lemma read_trivialization (fr : F.Framed T v) :
    ((a.hom.lineMap L)⁻¹).RegAt (G 0).support (a.hom.rawMap v) ∧
      AnalyticAt ℂ (fun z => (T z).eval (F.scaledRoot v)) 0 := by
  exact ⟨F.realize_regular e.compare.self_of_nhds fr.1,
    ((pt.regAt_eval (F.scaled_regular (x := T 0) fr.1)).comp e.hol).analyticAt⟩

include e in
lemma read_neck {l : D → ℂ} (fr : F.NeckFrame T v l)
    (sq : j.hom ≫ F.D.p ≫ F.q = (p.hom ≫ q.hom) ≫ a.hom)
    (ey : j.hom.rawMap F.D.y = y) :
    ∀ᶠ z in 𝓝 (0:D), τ z ≠ 0 → z.1-z.2 = l z * (g z).eval Yv := by
  filter_upwards [fr.root,F.read_root (P := P) e sq ey v] with z hr hz nz
  rw [hr,hz nz]

end JSP1045.Prym.WholeCover
#print axioms JSP1045.Prym.WholeCover.read_neck
