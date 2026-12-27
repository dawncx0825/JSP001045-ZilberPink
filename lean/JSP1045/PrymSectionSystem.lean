import JSP1045.PrymDivImageDescent
import JSP1045.PrymArcLocal

/-! Continuous arithmetic transport on a full quotient of the limiting
period. The two inverse matrices use independent rational splittings. -/
noncomputable section
set_option maxHeartbeats 350000
namespace JSP1045.Prym.Bank
open Matrix Function Filter _root_.Topology
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent HodgeMetric
open Lattice.Chart FlagGeneration.CurveDetection
local notation "η" => algebraMap ℚ ℂ
local notation "ρ" => algebraMap ℚ ℚ_[2]
local notation "K" => ℚ_[2]
variable {n m : Type} [DecidableEq n] [Fintype n] [Fintype m] [DecidableEq m]

structure Rows {S J : Hall} {b : CurveInduction S} (o : Hom J b.Y.H)
    (V : Coeff (H b) n) (A : J.Mark → Matrix m n ℂ) where
  zero : o.ψ b.t = 0
  eq : ∀ s t e, V.P t = GeneralLinearGroup.map η (V.shift s t e) * V.P s
  img (s) : ImageAt b (o.pt (J.loc s)) V (A s)
  onto (s) : Surjective (img s).β.mulVec
  ker (s) : ((img s).β.map η).mulVecLin.ker = (img s).N.mulVecLin.range

namespace Rows
variable [Current] {S J : Hall} {b : CurveInduction S} {o : Hom J b.Y.H}
    {V : Coeff (H b) n} {A : J.Mark → Matrix m n ℂ} (R : Rows (b := b) o V A)

def tr (s t : J.Mark) (p : J.Route (J.loc s) (J.loc t)) : GL m K :=
  ((R.img s).ytr (R.img t) R.eq (R.onto s) (R.onto t) (R.ker s) R.zero p).choose

variable {s t u : J.Mark}
lemma rel (v : Arc b o R.zero (J.loc s)) (w : Arc b o R.zero (J.loc t))
    (p : J.Route (J.loc s) (J.loc t)) :
    (R.tr s t p).val * ((R.img s).row v).map ρ =
      ((R.img t).row w).map ρ * (V.tr _ _ (v.up w p)).val :=
  ((R.img s).ytr (R.img t) R.eq (R.onto s) (R.onto t) (R.ker s) R.zero p).choose_spec.1 v w

def arc (s : J.Mark) : Arc b o R.zero (J.loc s) :=
  basicArc (b.x.comp o).exists_pass.choose_spec.symm
    (Classical.choice (basic_exists o R.zero (J.loc s)))

lemma cancel (v : Arc b o R.zero (J.loc s)) {X Y : GL m K}
    (e : X.val * ((R.img s).row v).map ρ = Y.val * ((R.img s).row v).map ρ) : X = Y := by
  obtain ⟨D,h⟩ := mulVec_surjective_iff_exists_right_inverse.mp
    ((Matrix.surjective_mulVec_map_iff _ ρ).mpr ((R.img s).onto v (R.onto s)))
  apply Units.ext
  simpa only [Matrix.mul_assoc,h,Matrix.mul_one] using congrArg (· * D) e

theorem trans (p : J.Route (J.loc s) (J.loc t)) (q : J.Route (J.loc t) (J.loc u)) :
    R.tr s u (p.trans q) = R.tr t u q * R.tr s t p := by
  apply R.cancel (s := s) (R.arc s)
  rw [R.rel (t := u) _ (R.arc u),Units.val_mul,Matrix.mul_assoc,R.rel (t := t) _ (R.arc t),
    ← Matrix.mul_assoc,R.rel (t := u) _ (R.arc u),Arc.tr_trans _ (R.arc t),Units.val_mul,Matrix.mul_assoc]

theorem continuous (s t : J.Mark) : Continuous (R.tr s t) := by
  let v := R.arc s
  let w := R.arc t
  have c : Continuous (fun p : J.Route (J.loc s) (J.loc t) => V.tr _ _ (v.up w p)) := by
    unfold v w arc
    simp only [basic_up]
    exact (V.continuous_tr _ _).comp ((basicEdge b o R.zero).continuous_up _ _)
  obtain ⟨D,h⟩ := mulVec_surjective_iff_exists_right_inverse.mp
    ((Matrix.surjective_mulVec_map_iff _ ρ).mpr ((R.img s).onto v (R.onto s)))
  obtain ⟨E,k⟩ := mulVec_surjective_iff_exists_right_inverse.mp
    ((Matrix.surjective_mulVec_map_iff _ ρ).mpr ((R.img t).onto w (R.onto t)))
  obtain ⟨c₁,c₂⟩ := Units.continuous_iff.mp c
  refine Units.continuous_iff.mpr ⟨?_,?_⟩
  · apply ((continuous_const (y := ((R.img t).row w).map ρ)).matrix_mul c₁
      |>.matrix_mul (continuous_const (y := D))).congr
    intro p
    dsimp only [Function.comp_apply]
    rw [← R.rel (s := s) (t := t) v w p,Matrix.mul_assoc,h,Matrix.mul_one]
  apply ((continuous_const (y := ((R.img s).row v).map ρ)).matrix_mul c₂
    |>.matrix_mul (continuous_const (y := E))).congr
  intro p
  apply (R.tr s t p).isUnit.mul_left_cancel
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,R.rel (s := s) (t := t) v w p,Matrix.mul_assoc _ (V.tr _ _ (v.up w p)).val _,
    Units.mul_inv,Matrix.mul_one,k,Units.mul_inv]

end Rows
end JSP1045.Prym.Bank
#print axioms JSP1045.Prym.Bank.Rows.continuous
