import JSP1045.PrymNearScope

/-! An open relative curve along a family of central parameters.
Only the trace on the central face is needed. -/
noncomputable section
set_option maxHeartbeats 450000
namespace JSP1045.Prym.MarkedSmoothing
open AlgebraicGeometry CategoryTheory Scheme Function Set Filter Topology
open OAI.NumberTheory.Transcendence Cell PeriodBounds.MarkedSystems Betti
open OAI.AlgebraicGeometry.ZilberPink Jacobi Tangent FlagGeneration.CurveDetection
open Central Near WholeCover
open scoped unitInterval

variable {K D : Hall} {X : SNC K.A} {ι : Type} {z : ι → (SFT.base (Sp K.A) ⟶ X.U)}
    {N : ℕ} (Z : MarkedSmoothing X z N) (F : WholeCover Z.W Z.u Z.C)
    (o : Hom D Z.C.Y.H)
    {S : Scheme.{0}} {Y : SFT S} {L : Y.X.Line} {a : Y.X.Raw}
    (E : DoubleCover L (a^2)) (ha : L.Reg a) (f : C(D.Pt,S.pt ℂ))

structure OpenFace where
  stable : Stable (X := Y) E ha f
  keep : Set (D.Pt × F.curve.X.pt ℂ)
  omitted : IsClosed {v : D.Pt × F.curve.X.pt ℂ |
    F.curve.π.pt v.2 = Z.C.Y.H.seat (o.pt v.1) ∧ v ∉ keep}
  kept : IsClosed {v : D.Pt × F.curve.X.pt ℂ |
    F.curve.π.pt v.2 = Z.C.Y.H.seat (o.pt v.1) ∧ v ∈ keep ∧ F.flip.hom.pt v.2 = v.2}
  fix : ∀ x z, F.curve.π.pt z = Z.C.Y.H.seat (o.pt x) → (x,z) ∉ keep → F.flip.hom.pt z = z
  home : {v : D.Pt × F.curve.X.pt ℂ |
    F.curve.π.pt v.2 = Z.C.Y.H.seat (o.pt v.1) ∧ v ∈ keep} ≃ₜ
    {v : D.Pt × (total (X := Y) E ha).X.pt ℂ | (total (X := Y) E ha).π.pt v.2 = f v.1}
  «over» : ∀ v, (home v).val.1 = v.val.1
  deck : ∀ v w, w.val.1 = v.val.1 → w.val.2 = F.flip.hom.pt v.val.2 →
    (home w).val.2 = (switch (X := Y) E ha).hom.pt (home v).val.2

end JSP1045.Prym.MarkedSmoothing
#print axioms JSP1045.Prym.MarkedSmoothing.OpenFace
