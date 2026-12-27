import JSP1045.PrymDivGammaMap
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

def FromGlobal (z : (single X).HN 1) : Prop :=
  ∃ a : ((NΓ R).obj (op X)).E 1, ((NΓ R).obj (op X)).Cycle a ∧ z = singleClass a

private theorem from_single (P Q : (SchFT R)ᵒᵖ ⥤ Cx) (A : NatX P Q)
    (b : (P.obj (op X)).E 1) (hb : (P.obj (op X)).Cycle b) :
    (cohSingleIso Q X).hom.H 1 (((single X).cohNat A).H 1
      ((cohSingleIso P X).inv.H 1 ((P.obj (op X)).cl b))) =
        (Q.obj (op X)).cl ((A.app (op X)).f 1 b) := by
  rw [square_H_apply (cohSingleIso_nat P A X),iso_inv_hom_H_apply,Cx.Hom.H_cl _ hb]


attribute [local irreducible] DiffSpace.derived DiffSpace.sections DiffSpace.into
  comparisonIso ordinaryGamma Geo.naive

private theorem from_global_cycle {U V : Opens X.X} {m : (omega X).Raw}
    (p : Patched (od X) U V m m 0)
    (b : (od X).cdga.cx.globalCx.E 1)
    (hb : (od X).cdga.cx.globalCx.Cycle b)
    (eq : p.z = (od X).cdga.cx.intoRsections.f 1 b) :
    FromGlobal p.realizedN := by
  have hp : (od X).cdga.cx.Rsections.cl p.z =
      (od X).cdga.cx.intoRsections.H 1 ((od X).cdga.cx.globalCx.cl b) := by
    rw [Cx.Hom.H_cl _ hb,eq]
  have ha := hb.map (ordinaryGamma X).hom
  refine ⟨_,ha,?_⟩
  apply (iso_qiso (cohSingleIso (N R) X) 1).1
  rw [Patched.realizedN_eq,singleClass, from_single (NΓ R) (N R) (Ninto R) _ ha,
    Patched.comparisonN,hp,square_H_apply (ordinaryGamma_square X),Cx.Hom.H_cl _ hb,
    Cx.Hom.H_cl _ ha]

def GloballyPatched (X : SchFT R) : Prop :=
  ∀ {m : (omega X).Raw} (U V : Opens X.X)
    (h : ∀ x, (omega X).RegAt x m)
    (low : ∀ x, Subsingleton (((od X).stalk x).cdga.Piece 2)),
    FromGlobal (globalPatched (od X) U V h low).realizedN

theorem globalPatched_class (X : SchFT R) : GloballyPatched X := by
  intro m U V h low
  exact from_global_cycle (X := X) (globalPatched (od X) U V h low) (globalOne (od X) h)
    (globalOne_d (od X) h low) rfl

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.globalPatched_class


