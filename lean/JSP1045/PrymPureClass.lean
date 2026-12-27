import JSP1045.NaiveForms

/-! Measuring absolute periods on an affine scheme by the integral of
a single global algebraic form along each loop. -/
noncomputable section
set_option maxHeartbeats 45000
namespace JSP1045.PanelGrowth

open AlgebraicGeometry CategoryTheory Module Opposite SFT Set
open OAI.NumberTheory.Transcendence Geo Cell Cx

attribute [local irreducible]
  DiffSpace.derived DiffSpace.sections DiffSpace.into Geo.toForm
  LogFam.space LogFam.Map.space LogFam.spaceScalar dRforms
attribute [local implicit_reducible] SFT.baseChangeFunctor

variable {i : ℤ} {R : Type} [CommRing R] {X : SchFT R}

def singleClass (a : ((NΓ R).obj (op X)).E i) : (Cell.single X).HN i :=
  ((Cell.single X).cohNat (Ninto R)).H i ((cohSingleIso (NΓ R) X).inv.H i
    (((NΓ R).obj (op X)).cl a))

theorem global_single [IsAffine X.X] (v : (Cell.single X).HN i) :
    ∃ a : ((NΓ R).obj (op X)).E i,
      ((NΓ R).obj (op X)).Cycle a ∧ v = singleClass (R := R) a := by
  obtain ⟨t,rfl⟩ := ((Cell.single X).qiso_cohNat_Ninto (fun _ => ‹IsAffine X.X›) i).2 v
  obtain ⟨c,hc,e⟩ := cl_surj ((cohSingleIso (NΓ R) X).hom.H i t)
  exact ⟨c,hc,by rw [singleClass,e,iso_hom_inv_H_apply]⟩

#print axioms JSP1045.PanelGrowth.global_single
variable {K : Type} [Field K] {σ : R →+* K} {Y : SchFT K}
    {a : ((NΓ R).obj (op X)).E i}

private theorem cycle_single {S T : Scheme.{0}} {A : SFT S} {B : SFT T}
    {u : S ⟶ T} {P : (SFT S)ᵒᵖ ⥤ Cx} {Q : (SFT T)ᵒᵖ ⥤ Cx}
    (α : Cx.NatX Q ((baseChangeFunctor u).op ⋙ P)) (d : Cart u A B)
    {a : (Q.obj (op B)).E i} (z : (Q.obj (op B)).Cycle a) :
    ((Along.singleCart d).pull α).H i ((cohSingleIso Q B).inv.H i ((Q.obj (op B)).cl a)) =
      (cohSingleIso P A).inv.H i ((P.obj (op A)).cl ((Along.pullObj α d.hom d.over).f i a)) := by
  apply (iso_qiso (cohSingleIso P A) i).1
  have sq : (cohSingleIso P A).hom.comp ((Along.singleCart d).pull α) =
      (Along.pullObj α d.hom d.over).comp (cohSingleIso Q B).hom :=
    Along.pull_single α d.hom d.over
  rw [square_H_apply sq,iso_inv_hom_H_apply,iso_inv_hom_H_apply,Cx.Hom.H_cl _ z]

theorem single_specialize (d : Cart (Sp.map σ) Y X) (ha : ((NΓ R).obj (op X)).Cycle a) :
    (Cell.single Y).fromN i ((Along.singleCart d).pullN i (singleClass a)) =
      Y.formsD i (((NΓ K).obj (op Y)).cl
        ((Along.pullObj (NΓbase σ) d.hom d.over).f i a)) := by
  exact (specializeN (Along.singleCart d)
    ((cohSingleIso (NΓ R) X).inv.H i (((NΓ R).obj (op X)).cl a))).trans
    ((congrArg ((Cell.single Y).fromForms i) (cycle_single (NΓbase σ) d ha)).trans
      (SFT.formsD_eq (X := Y) (i := i) _).symm)

end JSP1045.PanelGrowth
#print axioms JSP1045.PanelGrowth.single_specialize
