import JSP1045.PrymCarryRow
import JSP1045.PrymArcLocal

/-! Normalize the quotient using a dyadic row at a single anchor.
Along a local family of lifted paths, the normalization and the full
kernel condition propagate together. -/
noncomputable section
set_option maxHeartbeats 325000
namespace JSP1045.Prym.Bank
open Matrix Function Filter _root_.Topology
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent HodgeMetric
open Lattice.Chart FlagGeneration.CurveDetection
local notation "η" => algebraMap ℚ ℂ
local notation "ρ" => algebraMap ℚ ℚ_[2]
variable [Current] {n m : Type} [DecidableEq n] [Fintype n] [Fintype m]
    {S J : Hall} {b : CurveInduction S} {o : Hom J b.Y.H}
    {V : Coeff (H b) n} {z : o.ψ b.t = 0}

def CenterLimits (b : CurveInduction S) (o : Hom J b.Y.H) (V : Coeff (H b) n) : Prop :=
  ∀ s : J.Mark, ∃ (N : Matrix n n ℂ) (C : GL n ℂ), IsNilpotent N ∧
    FaceLimit b (o.pt (J.loc s)) V.P N C

variable (u : Arc b o z (J.loc J.zero)) (K : Matrix m n ℚ_[2])
    (eq : ∀ s t e, V.P t = GeneralLinearGroup.map η (V.shift s t e) * V.P s)
    (lim : CenterLimits b o V)

def NormalRow (V : Coeff (H b) n) (s : J.Mark) : Prop :=
  ∃ (A : Matrix m n ℂ) (R : ImageAt b (o.pt (J.loc s)) V A), Surjective R.β.mulVec ∧
    (R.β.map η).mulVecLin.ker = R.N.mulVecLin.range ∧
    ∀ v : Arc b o z (J.loc s),
      (R.row v).map ρ * (V.tr _ _ (u.up v (J.rope s))).val = K

include eq in
lemma all_rows {s : J.Mark} {A : Matrix m n ℂ} (R : ImageAt b (o.pt (J.loc s)) V A)
    (a : Arc b o z (J.loc s))
    (h : (R.row a).map ρ * (V.tr _ _ (u.up a (J.rope s))).val = K)
    (v : Arc b o z (J.loc s)) :
    (R.row v).map ρ * (V.tr _ _ (u.up v (J.rope s))).val = K := by
  have e := u.tr_trans a V.toArithmeticSystem v (J.rope s) (.refl _)
  rw [Site.FPath.trans_refl] at e
  rw [e,Units.val_mul,← Matrix.mul_assoc,R.swap eq a v,h]

include eq lim in
theorem normal_iff {s t : J.Mark} (v : Arc b o z (J.loc s)) (w : Arc b o z (J.loc t))
    (i : V.tr _ _ v.inertia = V.tr _ _ w.inertia)
    (tr : V.tr _ _ (u.up v (J.rope s)) = V.tr _ _ (u.up w (J.rope t))) :
    NormalRow u K V s ↔ NormalRow u K V t := by
  constructor
  · rintro ⟨A,R,sur,ker,h⟩
    obtain ⟨_,_,nil,f⟩ := lim t
    obtain ⟨B,W,a,d,r⟩ := R.carry eq sur ker v w i nil f
    refine ⟨B,W,a,d,all_rows u K eq W w ?_⟩
    rw [← r,← tr,h]
  rintro ⟨B,W,sur,ker,h⟩
  obtain ⟨_,_,nil,f⟩ := lim s
  obtain ⟨A,R,a,d,r⟩ := W.carry eq sur ker w v i.symm nil f
  refine ⟨A,R,a,d,all_rows u K eq R v ?_⟩
  rw [← r,tr,h]

end JSP1045.Prym.Bank
#print axioms JSP1045.Prym.Bank.normal_iff
