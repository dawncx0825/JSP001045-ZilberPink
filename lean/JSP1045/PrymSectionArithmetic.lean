import JSP1045.PrymSectionSystem
import JSP1045.PrymSectionDock

/-! From a continuous family of rational full quotients of a single
boundary section, construct the actual marked arithmetic system. -/
noncomputable section
set_option maxHeartbeats 340000
namespace JSP1045.Prym.Bank.Rows
open Matrix Function Filter _root_.Topology
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent HodgeMetric
open Lattice.Chart FlagGeneration.CurveDetection
local notation "η" => algebraMap ℚ ℂ
local notation "ρ" => algebraMap ℚ ℚ_[2]
local notation "K" => ℚ_[2]
variable {n m : Type} [DecidableEq n] [Fintype n] [Fintype m] [DecidableEq m]
    [Current] {S J : Hall} {b : CurveInduction S} {o : Hom J b.Y.H}
    {V : Coeff (H b) n} {A : J.Mark → Matrix m n ℂ} (R : Rows (b := b) o V A)

theorem sail (c : Continuous A) (s t : J.Mark) (q : Path.Homotopic.Quotient s t) :
    R.tr s t (J.sail (q.map J.loc)) = 1 := by
  obtain ⟨g,r⟩ := (b.x.comp o).exists_pass
  have loc := follows R.zero r.symm R.img R.eq c
  have k : IsLocallyConstant (fun i => R.tr J.zero i (J.rope i)) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro i
    filter_upwards [loc i] with j hj
    obtain ⟨p,v,w,e,l⟩ := hj
    let h := J.sail ((Path.Homotopic.Quotient.mk p).map J.loc)
    have a : R.tr i j h = 1 := by
      apply R.cancel (s := i) v
      rw [R.rel (t := j) v w]
      unfold h
      rw [l,Units.val_one,Matrix.mul_one,Units.val_one,Matrix.one_mul,e]
    have z := R.trans (s := J.zero) (t := i) (u := j) (J.rope i) h
    rw [a,one_mul] at z
    unfold h at z
    rw [J.rope_sail] at z
    exact z
  have h := R.trans (s := J.zero) (t := s) (u := t) (J.rope s) (J.sail (q.map J.loc))
  rw [J.rope_sail] at h
  exact mul_right_cancel ((h.symm.trans (k.apply_eq_of_preconnectedSpace t s)).trans
    (one_mul _).symm)

lemma rational (s t : J.Mark) (e : J.loc s = J.loc t) :
    ∃ L : GL m ℚ, R.tr s t (J.dock e) = GeneralLinearGroup.map ρ L ∧ A t = L.val.map η * A s :=
  (R.img s).dock (R.img t) R.zero e (R.arc s) _ (R.onto s) (R.onto t)
    (fun v => R.rel (s := s) (t := t) (R.arc s) v (J.dock e))

def system (c : Continuous A) : ArithmeticSystem 2 J m where
  tr := R.tr
  shift s t e := (R.rational s t e).choose
  continuous_tr := R.continuous
  tr_trans _ _ _ := R.trans
  tr_sail := R.sail c
  tr_dock s t e := (R.rational s t e).choose_spec.1

lemma system_period (c : Continuous A) (s t : J.Mark) (e : J.loc s = J.loc t) :
    A t = ((R.system c).shift s t e).val.map η * A s :=
  (R.rational s t e).choose_spec.2

end JSP1045.Prym.Bank.Rows
#print axioms JSP1045.Prym.Bank.Rows.system
