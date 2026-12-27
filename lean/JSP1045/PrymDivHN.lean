import JSP1045.PrymDivClass
import JSP1045.PrymDivAntiOmega
import OAI.NumberTheory.Transcendence.Geo.Along.Naive
import OAI.NumberTheory.Transcendence.MixedTate.Cell.CohOps

/-! Passing from a Čech cycle to a class in the same naive
de Rham realization used for periods of cells. -/
noncomputable section
set_option maxHeartbeats 180000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Function TopologicalSpace Opposite
open OAI.NumberTheory.Transcendence Geo

variable {K : Type} [CommRing K] {Y : SchFT K} {U V : Opens Y.X}
    {u v : (omega Y).Raw} {f : Y.X.Raw}

attribute [local irreducible] CxSh.god CxSh.sectionCx Cx.H Cx.Hom.H
  Cell.cohSingleIso

def singleN (Y : SchFT K) (x : ((N K).obj (op Y)).H 1) : (Cell.single Y).HN 1 :=
  (Cell.cohSingleIso (N K) Y).inv.H 1 x

theorem singleN_eq (Y : SchFT K) (x : ((N K).obj (op Y)).H 1) :
    (Cell.cohSingleIso (N K) Y).hom.H 1 (singleN Y x) = x := by
  unfold singleN
  rw [← AddMonoidHom.comp_apply, ← Cx.comp_H, Iso.inv_hom_id, Cx.id_H]
  rfl

def ordinaryIso (Y : SchFT K) : (od Y).cdga.cx.Rsections ≅ (N K).obj (op Y) :=
  eqToIso (by rfl)

attribute [local irreducible] DiffSpace.derived Geo.naive

def Patched.classN (a : Patched (od Y) U V u v f) : ((N K).obj (op Y)).H 1 :=
  (ordinaryIso Y).hom.H 1 ((od Y).cdga.cx.Rsections.cl a.z)

def Patched.hn (a : Patched (od Y) U V u v f) : (Cell.single Y).HN 1 :=
  singleN Y a.classN

theorem Patched.hn_eq (a : Patched (od Y) U V u v f) :
    (Cell.cohSingleIso (N K) Y).hom.H 1 a.hn = a.classN :=
  singleN_eq _ _

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.Patched.hn
#print axioms JSP1045.Prym.Graph.Patched.hn_eq
