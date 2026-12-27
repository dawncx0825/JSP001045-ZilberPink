import JSP1045.PrymArcArithmetic
import JSP1045.PrymArcInertia
import JSP1045.PrymArithmeticCut

/-! Passage from comparisons in the limiting frame on one section to
the full OpenAI Link on every edge over this section. -/
noncomputable section
set_option maxHeartbeats 440000
namespace JSP1045.Prym.Bank
open Matrix OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent HodgeMetric
open Lattice.Chart Filter _root_.Topology FlagGeneration.CurveDetection
open scoped unitInterval
local notation "η" => algebraMap ℚ ℂ
local notation "ρ" => algebraMap ℚ ℚ_[2]
variable [Current] {S J U : Hall} {b : CurveInduction S} {o : Hom J b.Y.H}
    {n m : Type} [DecidableEq n] [Fintype n] [Fintype m] [DecidableEq m]
    {V : Coeff (H b) n} {Y : Panel 2 J m}

structure Section (o : Hom J b.Y.H) (z : o.ψ b.t = 0) (V : Coeff (H b) n) (Y : Panel 2 J m) where
  dR : Matrix m n J.A
  filt (s : J.Mark) (p : ℤ) :
    (IteratedPeriods.standardFiltration V.grade p).map
      ((Y.P s).val * dR.map (J.eval s)).mulVecLin ≤ (Y.fiber s).F p
  img (s : J.Mark) : ImageAt b (o.pt (J.loc s)) V ((Y.P s).val * dR.map (J.eval s))
  onto (s) : Function.Surjective (img s).β.mulVec
  weight (s a) :
    (MumfordTate.Spec.mw (img s).N a).map ((img s).β.map η).mulVecLin ≤ (Y.fiber s).W a
  ar (s t : J.Mark) (p : J.Route (J.loc s) (J.loc t)) :
    ∃ (v : Arc b o z (J.loc s)) (w : Arc b o z (J.loc t)),
      (Y.tr s t p).val * ((img s).row v).map ρ =
        ((img t).row w).map ρ * (V.tr _ _ (v.up w p)).val

variable {e : Edge J.A U.A} (r : Bank (D := J) (U := U) b e)
    (eq : ∀ s t h, V.P t = GeneralLinearGroup.map η (V.shift s t h) * V.P s)

def link (R : Section (b := b) r.origin r.origin_zero V Y)
    (equiv : ∀ s t h, V.P t = GeneralLinearGroup.map η (V.shift s t h) * V.P s) :
    Link e (V.pull r.f) (Hom.id J) Y where
  dR := R.dR
  filt := R.filt
  β s v := (R.img s).row (r.arc (x := J.loc s) v)
  onto s v := (R.img s).onto (r.arc (x := J.loc s) v) (R.onto s)
  ar s t v w p := by
    rw [Hom.id_send]
    obtain ⟨a,d,h⟩ := R.ar s t p
    have q := (R.img s).move equiv (R.img t) a (r.arc (x := J.loc s) v)
      d (r.arc (x := J.loc t) w) p (Y.tr s t p).val h
    erw [← r.up (x := J.loc s) (y := J.loc t) v w p] at q
    exact q
  cmp s v := (R.img s).cmp (r.arc (x := J.loc s) v)
  turn s v T h := by
    let a := r.arc (x := J.loc s) v
    have k : (V.tr _ _ a.inertia).val = T.map ρ := by
      dsimp only [a]
      erw [← r.inertia (x := J.loc s) v]
      exact h
    exact a.inertia_weight V equiv (R.img s).faces (R.img s).nil (R.img s).β
      (R.img s).kill (Y.fiber s).W (R.weight s) T k

end JSP1045.Prym.Bank
#print axioms JSP1045.Prym.Bank.link
