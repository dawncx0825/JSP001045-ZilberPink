import JSP1045.PrymDivGlobalRaw
import JSP1045.PrymDivHN
import JSP1045.PrymPureClass

/-! The global representatives specialize into F¹ on every
projective complex fiber, in the actual Betti comparison. -/
noncomputable section
set_option maxHeartbeats 175000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite Function
open OAI.NumberTheory.Transcendence LogSch LogFam Geo Cx Cell
open JSP1045.PanelGrowth
attribute [local irreducible] CxSh.sectionCx CxSh.god CxSh.Arrow.rg
  CxSh.Arrow.onSection CxSh.intoRsections Cx.Hom.H Cx.H Cell.cohPairIso
  Cell.cohSingleIso

variable {R : Type} [CommRing R] {X : SchFT R}


private theorem transported {A B C D : Cx} (f : A.Hom B) (g : C.Hom D)
    (e : A = C) (h : B = D) (k : HEq f g)
    (i : A ≅ C) (j : B ≅ D) (hi : i = eqToIso e) (hj : j = eqToIso h) :
    j.hom.comp f = g.comp i.hom := by
  subst i j C D
  rw [eq_of_heq k] <;> rfl

private theorem intoDiff (P : DiffSpace) :
    HEq P.diff.cdga.cx.intoRsections (DiffSpace.into.obj P) := HEq.rfl

private theorem dG (P : DiffSpace) :
    P.diff.cdga.cx.globalCx = DiffSpace.sections.obj P := by rfl
private theorem dN (P : DiffSpace) :
    P.diff.cdga.cx.Rsections = DiffSpace.derived.obj P := by rfl

attribute [local irreducible] DiffSpace.derived DiffSpace.sections DiffSpace.into
private theorem intoAt (Y : SchFT R) :
    HEq (od Y).cdga.cx.intoRsections ((Ninto R).app (op Y)) :=
  (intoDiff ((naiveSpaces R).obj Y)).trans (heq_of_eq
    (DiffSpace.into.eval_app (naiveSpaces R) (op Y)).symm)

private theorem sameG (Y : SchFT R) : (od Y).cdga.cx.globalCx = (NΓ R).obj (op Y) :=
  (dG ((naiveSpaces R).obj Y)).trans (DiffSpace.sections.eval_obj (naiveSpaces R) (op Y)).symm
private theorem sameN (Y : SchFT R) : (od Y).cdga.cx.Rsections = (N R).obj (op Y) :=
  (dN ((naiveSpaces R).obj Y)).trans (DiffSpace.derived.eval_obj (naiveSpaces R) (op Y)).symm

def comparisonIso (Y : SchFT R) : (od Y).cdga.cx.Rsections ≅ (N R).obj (op Y) :=
  eqToIso (sameN Y)

attribute [local irreducible] Geo.naive
variable {U V : Opens X.X} {u v : (omega X).Raw} {f : X.X.Raw}
def Patched.comparisonN (a : Patched (od X) U V u v f) : ((N R).obj (op X)).H 1 :=
  (comparisonIso X).hom.H 1 ((od X).cdga.cx.Rsections.cl a.z)

def Patched.realizedN (a : Patched (od X) U V u v f) : (Cell.single X).HN 1 :=
  singleN X a.comparisonN

theorem Patched.realizedN_eq (a : Patched (od X) U V u v f) :
    (Cell.cohSingleIso (N R) X).hom.H 1 a.realizedN = a.comparisonN :=
  singleN_eq _ _

def ordinaryGamma (Y : SchFT R) : (od Y).cdga.cx.globalCx ≅ (NΓ R).obj (op Y) :=
  eqToIso (sameG Y)



theorem ordinaryGamma_square (Y : SchFT R) :
    (comparisonIso Y).hom.comp (od Y).cdga.cx.intoRsections =
      ((Ninto R).app (op Y)).comp (ordinaryGamma Y).hom := by
  exact transported (od Y).cdga.cx.intoRsections ((Ninto R).app (op Y))
    (sameG Y) (sameN Y) (intoAt Y) (ordinaryGamma Y) (comparisonIso Y) rfl rfl

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.ordinaryGamma_square


