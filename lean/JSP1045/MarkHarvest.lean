import JSP1045.MarkAffine
import OAI.NumberTheory.Transcendence.Geo.Smooth.SNCBasic
import OAI.NumberTheory.Transcendence.PeriodRelations.Premeasurement.Reachability

/-! Top affine realization using the characteristic-zero reachability proof.
This only needs the affine portion of the upstream period detection theorem. -/
namespace JSP1045.BettiFrame
open OAI.NumberTheory.Transcendence
open PeriodRelations.Premeasurement TopAffine

theorem affineHarvest [Cell.HBFinite] [Cell.KunB] [Resolution] [Betti.AnRegular]
    [Betti.Poincare] (pairs : PairInduction) (susp : SuspensionTransfer)
    (model : SuspensionModel) (wl : WeakLefschetz.Affine) (sl : WeakLefschetz.Slice)
    (cover : PeriodRelations.Marked.FullCover) : Harvest :=
  Affine.proveHarvest wl sl susp model
    (Affine.AllReachable.of_hypotheses pairs susp model wl cover)

open AlgebraicGeometry

/-- The smooth affine source from the reachability proof already comes
with a smooth projective compactification and SNC boundary. -/
noncomputable def compactSource {k : Type} [Field k] {s : k →+* ℂ}
    (F : Farm s) : SNC k where
  bar := F.X
  Label := F.isB
  D i := F.D i.val
  snc := F.snc.restrict Subtype.val_injective
  projective := F.projective
  U := F.A
  j := F.X.openImm F.U
  openImm := inferInstance
  range z := by
    rw [SFT.openImm_hom, F.U.range_ι]
    exact (F.memU z).trans ⟨fun h i => h _ i.prop, fun h i hi => h ⟨i,hi⟩⟩

end JSP1045.BettiFrame
#print axioms JSP1045.BettiFrame.affineHarvest
