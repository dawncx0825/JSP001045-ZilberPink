import JSP1045.FiberCosts
import JSP1045.PrymPureClass

/-! Measuring absolute periods on an affine scheme by the integral of
a single global algebraic form along each loop. -/
noncomputable section
set_option maxHeartbeats 66000
namespace JSP1045.PanelGrowth

open AlgebraicGeometry CategoryTheory Module Opposite SFT Set
open OAI.NumberTheory.Transcendence Geo Cell Betti Analytic Cx
open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi.GrowthData
open scoped unitInterval

attribute [local irreducible]
  DiffSpace.derived DiffSpace.sections DiffSpace.into Geo.toForm
  LogFam.space LogFam.Map.space LogFam.spaceScalar dRforms
attribute [local implicit_reducible] SFT.baseChangeFunctor

theorem single_value {A K : Type} [CommRing A] [Field K] [Geo.Comparison]
    {X : SchFT A} {Y : SchFT K} {eta : A →+* K} {ι : K →+* ℂ} {s : A →+* ℂ}
    (e : ι.comp eta = s) (d : SFT.Cart (Sp.map eta) Y X)
    {a : ((NΓ A).obj (op X)).E 1} (ha : ((NΓ A).obj (op X)).Cycle a)
    {x : X.pt (Sp.pt s)} (p : Path x x) :
    ∃ (y : Y.pt (Sp.pt ι)) (q : Path y y),
      (∀ r, d.an (hol_pt_comp e) (q r) = p r) ∧
      loopValue q (singleB (Sp.pt ι) ℂ 1 Y ((Cell.single Y).period ι 1
        (Y.formsD 1 (((NΓ K).obj (op Y)).cl
          ((Along.pullObj (NΓbase eta) d.hom d.over).f 1 a))))) =
      loopValue p (rawN X s 1 (singleClass a)) := by
  let E := d.ptHomeo (hol_pt_comp e)
  let q := p.map E.symm.continuous
  have eq (r) : d.an (hol_pt_comp e) (q r) = p r := E.apply_symm_apply _
  refine ⟨_,q,eq,?_⟩
  have z := rawN_pullN_cart e d (singleClass a)
  rw [rawN_field,single_specialize d ha] at z
  refine (congrArg (loopValue q) z).trans ?_
  refine (loopValue_pull (d.an (hol_pt_comp e)) q _).trans ?_
  exact DFunLike.congr_fun (loopValue_congr (A := ℂ) (p := q.map E.continuous)
    (q := p) eq) _

end JSP1045.PanelGrowth
#print axioms JSP1045.PanelGrowth.single_value
