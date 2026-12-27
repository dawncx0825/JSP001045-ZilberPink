import OAI.NumberTheory.Transcendence.Geo.Deligne.CompareForms
import OAI.NumberTheory.Transcendence.Geo.Analytic.PeriodIntegration
import OAI.NumberTheory.Transcendence.Cell.RelativePeriods

/-! Relative forms over a general base ring and their specialization
to de Rham cohomology over a field. -/
noncomputable section
namespace JSP1045.PanelGrowth

open AlgebraicGeometry CategoryTheory Module Opposite
open OAI.NumberTheory.Transcendence Geo Cell Cx

attribute [local irreducible]
  DiffSpace.derived DiffSpace.sections DiffSpace.into
  LogFam.space LogFam.Map.space LogFam.spaceScalar dRforms
attribute [local implicit_reducible] SFT.baseChangeFunctor

set_option maxHeartbeats 40000
variable {R : Type} [CommRing R] {K : Type} [Field K]
    {X D : SchFT R} {Y E : SchFT K} {i : ℤ}

def classN (f : D ⟶ X) (i : ℤ) (a : ((NΓ R).obj (op X)).E i)
    (b : ((NΓ R).obj (op D)).E (i-1)) : (Cell.pair f).HN i :=
  ((Cell.pair f).cohNat (Ninto R)).H i ((cohPairIso (NΓ R) f).inv.H i
    ((fiber ((NΓ R).map f.op)).cl (fiber.mk a b)))

def closedN (f : D ⟶ X) {i : ℤ} (a : ((NΓ R).obj (op X)).E i)
    (b : ((NΓ R).obj (op D)).E (i-1)) : Prop :=
  (fiber ((NΓ R).map f.op)).Cycle (fiber.mk a b)

theorem globalN [IsAffine X.X] [IsAffine D.X] (f : D ⟶ X) (v : (Cell.pair f).HN i) :
    ∃ (a : ((NΓ R).obj (op X)).E i) (b : ((NΓ R).obj (op D)).E (i-1)),
      closedN f a b ∧ v = classN f i a b := by
  obtain ⟨t,rfl⟩ := ((Cell.pair f).qiso_cohNat_Ninto (by
    rintro (_ | _)
    · exact ‹IsAffine D.X›
    · exact ‹IsAffine X.X›) i).2 v
  obtain ⟨c,hc,e⟩ := cl_surj ((cohPairIso (NΓ R) f).hom.H i t)
  exact ⟨fiber.fst c,fiber.snd c,hc,by rw [classN,fiber.mk_eta,e,iso_hom_inv_H_apply]⟩

theorem specializeN {U : Cell (SchFT R)} {W : Cell (SchFT K)}
    {σ : R →+* K} (w : Along W U (Sp.map σ)) (x : (U.coh (NΓ R)).H i) :
    W.fromN i (w.pullN i ((U.cohNat (Ninto R)).H i x)) =
      W.fromForms i ((w.pull (NΓbase σ)).H i x) := by
  rw [Along.pullN_apply,← square_H_apply (w.pull_square (NΓbase σ) (Nbase σ)
    (Ninto R) (Ninto K) (fun Y => congrArg (fun a => Cx.NatX.app a (op Y))
      (Ninto_base σ).symm)),fromN_apply,fromForms_apply]
  rw [dRforms,cohNat_comp,Hom.comp_H]
  rfl

private theorem cycle_specialize {U W X D Y E : Cx} {f : X ⟶ₖ D} {g : Y ⟶ₖ E}
    (u : X ⟶ₖ Y) (v : D ⟶ₖ E) (h : g.comp u = v.comp f)
    (e : U ≅ fiber f) (r : W ≅ fiber g) (p : U ⟶ₖ W)
    (s : r.hom.comp p = (fiber.map u v h).comp e.hom)
    {a : X.E i} {b : D.E (i-1)} (z : (fiber f).Cycle (fiber.mk a b)) :
    (Y.Cycle (u.f i a) ∧ g.f i (u.f i a) = E.d (sub_add_cancel i 1) (v.f (i-1) b)) ∧
    p.H i (e.inv.H i ((fiber f).cl (fiber.mk a b))) =
      r.inv.H i ((fiber g).cl (fiber.mk (u.f i a) (v.f (i-1) b))) := by
  refine ⟨(fiber.cycle_iff _).mp (z.map (fiber.map u v h)),?_⟩
  apply (iso_qiso r i).1
  rw [square_H_apply s,iso_inv_hom_H_apply,iso_inv_hom_H_apply,Cx.Hom.H_cl _ z]
  rfl

theorem specialize_pair {f : D ⟶ X} {g : E ⟶ Y}
    {σ : R →+* K} {a : ((NΓ R).obj (op X)).E i} {b : ((NΓ R).obj (op D)).E (i-1)}
    (c : SFT.Cart (Sp.map σ) E D) (d : SFT.Cart (Sp.map σ) Y X)
    (h : c.Comm d g f) (z : closedN f a b) :
    let u := (Along.pullObj (NΓbase σ) d.hom d.over).f i a
    let v := (Along.pullObj (NΓbase σ) c.hom c.over).f (i-1) b
    PairFormCycle g u v ∧
      (Cell.pair g).fromN i ((Along.pairCart g f c d h).pullN i (classN f i a b)) =
        pairForm g i u v := by
  have r := cycle_specialize (Along.pullObj (NΓbase σ) d.hom d.over)
    (Along.pullObj (NΓbase σ) c.hom c.over)
    (Along.pullObj_naturality (NΓbase σ) g f _ _ _ _ h.eq)
    (cohPairIso (NΓ R) f) (cohPairIso (NΓ K) g) _
    (Along.pull_pairCart (NΓbase σ) g f c d h) z
  refine ⟨r.1,?_⟩
  rw [classN,specializeN,pairForm]
  exact congrArg _ r.2

end JSP1045.PanelGrowth
#print axioms JSP1045.PanelGrowth.globalN
#print axioms JSP1045.PanelGrowth.specialize_pair
