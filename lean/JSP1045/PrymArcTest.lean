import JSP1045.PrymArcLink
import JSP1045.PrymArcAnchor

/-! A single arithmetic test uses only the ordinary section of the
induction chart and one ray at mark zero. -/
noncomputable section
namespace JSP1045.Prym.Bank
open Matrix OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent HodgeMetric
open Lattice.Chart Filter _root_.Topology FlagGeneration.CurveDetection
open scoped Matrix.Norms.Elementwise
local notation "η" => algebraMap ℚ ℂ
local notation "ρ" => algebraMap ℚ ℚ_[2]
variable [Current] {S J : Hall} {b : CurveInduction S} {o : Hom J b.Y.H}
    {n m : Type} [DecidableEq n] [Fintype n] [Fintype m] [DecidableEq m]
    {V : Coeff (H b) n} {Y : Panel 2 J m}

structure Single (o : Hom J b.Y.H) (z : o.ψ b.t = 0) (V : Coeff (H b) n) (Y : Panel 2 J m) where
  dR : Matrix m n J.A
  filt (s : J.Mark) (p : ℤ) :
    (IteratedPeriods.standardFiltration V.grade p).map
      ((Y.P s).val * dR.map (J.eval s)).mulVecLin ≤ (Y.fiber s).F p
  img (s : J.Mark) : ImageAt b (o.pt (J.loc s)) V ((Y.P s).val * dR.map (J.eval s))
  onto (s) : Function.Surjective (img s).β.mulVec
  weight (s a) :
    (MumfordTate.Spec.mw (img s).N a).map ((img s).β.map η).mulVecLin ≤ (Y.fiber s).W a
  u : Arc b o z (J.loc J.zero)
  test (q : J.Anchor) :
    (Y.tr _ _ q).val * ((img J.zero).row u).map ρ =
      ((img J.zero).row u).map ρ * (V.tr _ _ (u.up u q)).val

def Tests (Y : Panel 2 S m) (b : CurveInduction S) (V : Coeff (H b) n) : Prop :=
  ∀ (J : Hall) (g : Pass J S) (o : Hom J b.Y.H) (z : o.ψ b.t = 0),
    b.x.comp o = g.toHom → Nonempty (Single (b := b) o z V (Y.pull g))

omit [Current] in
theorem cont_product (h : Continuous Y.P) (dR : Matrix m n J.A) :
    Continuous (fun s => (Y.P s).val * dR.map (J.eval s)) :=
  (Units.continuous_val.comp h).matrix_mul
    (continuous_matrix (fun i j => (Sol.continuous_apply (dR i j)).comp J.loc.continuous))

end JSP1045.Prym.Bank
#print axioms JSP1045.Prym.Bank.cont_product
