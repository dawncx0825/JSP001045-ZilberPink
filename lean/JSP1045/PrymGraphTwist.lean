import JSP1045.PrymGraphActors
import JSP1045.PrymDivFactorEdge
import JSP1045.PrymFlexibleRelay

/-! The character supplied by the arithmetic comparison acts on the
Prym factor. The positive inertia and all rational rows are unchanged. -/
noncomputable section
set_option maxHeartbeats 390000
namespace JSP1045.Prym.Graph
open Matrix OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent FlagGeneration.CurveDetection
open Lattice.Chart Bank Cusp HallTile
local notation "K" => ℚ_[2]
variable [Current] {S J : Hall} {n l : Type} [Fintype n] [DecidableEq n] [Fintype l] [DecidableEq l]
    {b : CurveInduction S} {o : Hom J b.Y.H} {z : o.ψ b.t = 0}
    {u : Pass J S} (r : b.x.comp o = u.toHom)
    {s : J.Mark} (a : MarkedRay (H b) (basicEdge b o z) (J.loc s).toRingHom)
    (V : Coeff (H b) n)

lemma unchanged (C : Factor S) :
    ((C.pull (b.x.comp b.star.loc)).coeff V).tr _ _ a.inertia = V.tr _ _ a.inertia := by
  apply Units.ext
  change (((C.pull (b.x.comp b.star.loc)).system V.toArithmeticSystem).tr _ _ a.inertia).val = _
  rw [Factor.system_val,C.edge_inertia _ b.x.ψ rfl a,Units.val_one,map_one,one_smul]

include r in
lemma twisted (C : Factor S) (q : J.Route (J.loc s) (J.loc s)) :
    (((C.pull (b.x.comp b.star.loc)).coeff V).tr _ _ (a.up a q)).val =
      algebraMap ℤ_[2] K ((C.pull u.toHom).tr q).val • (V.tr _ _ (a.up a q)).val := by
  change (((C.pull (b.x.comp b.star.loc)).system V.toArithmeticSystem).tr _ _ (a.up a q)).val = _
  rw [Factor.system_val,C.edge_up u.toHom _ b.x.ψ (congrArg Hom.ψ r) rfl a a q]

theorem support (v : MarkedRay (H b) (basicEdge b o z) (J.loc J.zero).toRingHom)
    (P : ArithmeticSystem 2 J l) (G : (n → K) → (l → K) → Prop)
    (h : Relayed u (basicArc r v) V.toArithmeticSystem P G) :
    ∃ C : Factor S, Supported v ((C.pull (b.x.comp b.star.loc)).coeff V) P G := by
  obtain ⟨sh,C,W,d,pd,et,fin,sur,act⟩ := h
  refine ⟨C,?_,W,d,pd,et,fin,sur,?_⟩
  · unfold logMat
    rw [unchanged]
    rw [basic_inertia] at sh
    exact sh
  intro q x y m
  have ha := act q x y m
  rw [basic_up] at ha
  erw [twisted r v V,Matrix.smul_mulVec,tr_based P d pd q]
  exact ha

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.support
