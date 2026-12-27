import JSP1045.PrymArcTest
import JSP1045.PrymSectionArithmetic
import JSP1045.PrymWeightConstant
import JSP1045.PrymRowWeight

/-! Assemble the marked period panel from full quotient rows and a
de Rham frame. The pullback of the period matrix fixes the Hodge
filtration, and time-zero inertia fixes the weight filtration. -/
noncomputable section
set_option maxHeartbeats 360000
namespace JSP1045.Prym.Bank.Rows
open Matrix Function Filter _root_.Topology
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems IteratedPeriods
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent HodgeMetric
open Lattice.Chart FlagGeneration.CurveDetection
local notation "η" => algebraMap ℚ ℂ
variable {n m : Type} [DecidableEq n] [Fintype n] [Fintype m] [DecidableEq m]
    [Current] {S J : Hall} {b : CurveInduction S} {o : Hom J b.Y.H}
    {V : Coeff (H b) n} {A : J.Mark → Matrix m n ℂ} (R : Rows (b := b) o V A)

structure Frame (R : Rows (b := b) o V A) where
  cont : Continuous A
  fiber (s : J.Mark) : MHS m
  weight (s) : (fiber s).W = (R.img s).weight
  flag (s p) : (fiber s).F p = (standardFiltration V.grade p).map (A s).mulVecLin
  dR : Matrix m n J.A
  split : Matrix n m J.A
  right : dR * split = 1
  exact (s) : A s * split.map (J.eval s) * dR.map (J.eval s) = A s

namespace Frame
variable {R} (F : R.Frame)

def hodge : HodgeSystem 2 J m where
  toArithmeticSystem := R.system F.cont
  fiber := F.fiber
  weight s t := by
    obtain ⟨g,e⟩ := (b.x.comp o).exists_pass
    rw [F.weight,F.weight]
    exact weight_constant R.zero e.symm R.img R.eq F.cont s t
  morph s t e := by
    have h := R.system_period F.cont s t e
    refine ⟨isRationalPoint_matrix_iff_range.mpr ⟨_,rfl⟩,fun i => ?_,fun p => ?_⟩
    · rw [F.weight,F.weight]
      exact (R.img s).weight_shift (R.img t) R.eq (R.arc s) e _ h i
    rw [F.flag,F.flag,h,mulVecLin_mul,Submodule.map_comp]

def value (s : J.Mark) : Matrix m m ℂ := A s * F.split.map (J.eval s)

lemma invertible (s : J.Mark) : IsUnit (F.value s) := by
  apply mulVec_surjective_iff_isUnit.mp
  have sa : Surjective (A s).mulVec := by
    rw [← (R.img s).comparison]
    have a := (Matrix.surjective_mulVec_map_iff _ η).mpr (R.onto s)
    intro v
    obtain ⟨w,rfl⟩ := a v
    obtain ⟨x,rfl⟩ := mulVec_surjective_iff_isUnit.mpr (R.img s).C.isUnit w
    exact ⟨x,by rw [mulVec_mulVec]⟩
  intro v
  obtain ⟨w,rfl⟩ := sa v
  exact ⟨F.dR.map (J.eval s) *ᵥ w,by rw [mulVec_mulVec,value,F.exact]⟩

def panel : Panel 2 J m where
  toHodgeSystem := F.hodge
  P s := (F.invertible s).unit
  P_eq s t e := by
    apply Units.ext
    change A t * F.split.map (J.eval t) =
      ((R.system F.cont).shift s t e).val.map η * (A s * F.split.map (J.eval s))
    rw [R.system_period F.cont s t e,Matrix.mul_assoc,show J.eval t = J.eval s from
      congrArg Sol.toRingHom e.symm]

lemma period (s) : (F.panel.P s).val * F.dR.map (J.eval s) = A s := F.exact s

include F in
theorem hasSingle (Y : Panel 2 J m) (dR : Matrix m n J.A)
    (per : ∀ s, (Y.P s).val * dR.map (J.eval s) = A s)
    (h : ∀ s, Y.fiber s = F.fiber s)
    (t : ∀ p : J.Anchor, Y.tr _ _ p = R.tr J.zero J.zero p) :
    Nonempty (Single (b := b) o R.zero V Y) := by
  have eq : A = fun s => (Y.P s).val * dR.map (J.eval s) := funext fun s => (per s).symm
  subst A
  refine ⟨⟨dR,fun s p => ?_,R.img,R.onto,fun s a => ?_,R.arc J.zero,fun p => ?_⟩⟩
  · rw [h,F.flag]
  · rw [h,F.weight];exact le_rfl
  rw [t]
  exact R.rel (s := J.zero) (t := J.zero) _ _ p

def single : Single (b := b) o R.zero V F.panel :=
  Classical.choice (F.hasSingle F.panel F.dR F.period (fun _ => rfl) (fun _ => rfl))

end Frame
end JSP1045.Prym.Bank.Rows
#print axioms JSP1045.Prym.Bank.Rows.Frame.panel
#print axioms JSP1045.Prym.Bank.Rows.Frame.single
