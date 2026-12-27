import OAI.AlgebraicGeometry.ZilberPink.Pink.PureAtoms
import OAI.AlgebraicGeometry.ZilberPink.Pink.RealTwist
import JSP1045.PinkGrowthFlow
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! The real Lie algebra of a rational group and its adjoint flow. -/
noncomputable section
namespace JSP1045.PinkGrowth
open OAI.AlgebraicGeometry.ZilberPink.Pink
open OAI.NumberTheory.Transcendence Groups Matrix NormedSpace
open QGrp
attribute [local instance 100] LieRing.ofAssociativeRing
open scoped Matrix.Norms.Operator

scoped instance lieRealScalar (G : QGrp) : LieAlgebra ℝ G.lie where
  lie_smul t x y := by rw [← Complex.coe_smul,← Complex.coe_smul,lie_smul]

def RealLie (G : QGrp) : LieSubalgebra ℝ G.lie where
  toSubmodule := G.clear
  lie_mem' := by
    intro x y hx hy
    change G.lieCc ⁅x,y⁆ = ⁅x,y⁆
    have a : twist cc x.val = x.val := congrArg Subtype.val (show G.lieCc x = x from hx)
    have b : twist cc y.val = y.val := congrArg Subtype.val (show G.lieCc y = y from hy)
    apply Subtype.ext
    change twist cc (x.val * y.val - y.val * x.val) = x.val * y.val - y.val * x.val
    rw [twist_sub,twist_matrix_mul,twist_matrix_mul,a,b]

variable {G : QGrp}

def actReal (g : G) (hg : g ∈ G.pts ℝ) : RealLie G →ₗ⁅ℝ⁆ RealLie G where
  toFun x := ⟨G.ad g x.val,by
    change G.lieCc (G.ad g x.val) = G.ad g x.val
    rw [G.lieCc_ad,(G.real_iff).mp hg,show G.lieCc x.val = x.val from x.property]⟩
  map_add' x y := Subtype.ext (map_add (G.ad g) x.val y.val)
  map_smul' c x := Subtype.ext (map_smul ((G.ad g).restrictScalars ℝ) c x.val)
  map_lie' {x y} := Subtype.ext ((lieConj g).map_lie x.val y.val)

lemma actReal_inv (g : G) (hg : g ∈ G.pts ℝ) (x : RealLie G) :
    actReal g⁻¹ ((G.pts ℝ).inv_mem hg) (actReal g hg x) = x := by
  apply Subtype.ext
  change G.ad g⁻¹ (G.ad g x.val) = _
  rw [← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one,Module.End.one_apply]

def adR (g : G) (hg : g ∈ G.pts ℝ) : RealLie G ≃ₗ⁅ℝ⁆ RealLie G where
  toLieHom := actReal g hg
  invFun := actReal g⁻¹ ((G.pts ℝ).inv_mem hg)
  left_inv := actReal_inv g hg
  right_inv x := by
    apply Subtype.ext
    change G.ad g (G.ad g⁻¹ x.val) = _
    rw [← Module.End.mul_apply,← map_mul,mul_inv_cancel,map_one,Module.End.one_apply]

lemma adR_mul {g h : G} (a : g ∈ G.pts ℝ) (b : h ∈ G.pts ℝ)
    (x : RealLie G) : adR (g*h) ((G.pts ℝ).mul_mem a b) x = adR g a (adR h b x) := by
  apply Subtype.ext
  change G.ad (g*h) x.val = G.ad g (G.ad h x.val)
  rw [map_mul,Module.End.mul_apply]

def matR (G : QGrp) : RealLie G →ₗ[ℝ] G.Mat :=
  (G.inLie.restrictScalars ℝ).comp (RealLie G).toSubmodule.subtype

def runR (X : RealLie G) (t : ℝ) : RealLie G ≃ₗ⁅ℝ⁆ RealLie G :=
  adR (G.ex (t • X.val)) (G.steam_clear.ex (G.clear.smul_mem t X.property))

lemma runR_eq (X Y : RealLie G) (t : ℝ) :
    matR G (runR X t Y) = exp (t • matR G X) * matR G Y * exp (t • -matR G X) := by
  change (G.ad (G.ex (t • X.val)) Y.val).val = _
  rw [G.ad_val,← G.ex_neg,smul_neg]
  rfl

lemma runR_fixed (X : RealLie G) (t : ℝ) : runR X t X = X := by
  apply Subtype.ext
  apply Subtype.ext
  change matR G (runR X t X) = matR G X
  have c : Commute (t • matR G X) (matR G X) := (Commute.refl _).smul_left t
  rw [runR_eq,c.exp_left.eq,mul_assoc,smul_neg]
  have inv : exp (t • matR G X) * exp (-(t • matR G X)) = 1 := by
    change G.mat (G.ex (t • X.val)) * G.mat (G.ex (-(t • X.val))) = 1
    rw [G.ex_neg,← G.mat_mul,mul_inv_cancel,G.mat_one]
  rw [inv,mul_one]

lemma runR_deriv (X Y : RealLie G) (t : ℝ) :
    HasDerivAt (fun s => matR G (runR X s Y)) (matR G ⁅X,runR X t Y⁆) t := by
  let x := matR G X
  let y := matR G Y
  change HasDerivAt _ (x * matR G (runR X t Y) - matR G (runR X t Y) * x) t
  simp only [runR_eq]
  have e := ((hasDerivAt_exp_smul_const' x t).mul_const y).mul
    (hasDerivAt_exp_smul_const (-x) t)
  simp only [Pi.mul_def,mul_neg,← sub_eq_add_neg,mul_assoc] at e ⊢
  exact e

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def adjointFlow (J : RealLie G ≃ₗ[ℝ] V) : Flow J where
  run := runR
  start X w := by
    apply Subtype.ext
    change G.ad (G.ex ((0:ℝ) • X.val)) w.val = w.val
    rw [zero_smul,G.ex_zero,map_one,Module.End.one_apply]
  fixed := runR_fixed
  diff X Y t := by
    have k : Function.Injective (matR G) := fun _ _ e => Subtype.ext (Subtype.ext e)
    obtain ⟨p,hp⟩ := (matR G).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr k)
    let f := (J.toLinearMap.comp p).toContinuousLinearMap
    have a (w) : f (matR G w) = J w := congrArg J (DFunLike.congr_fun hp w)
    have d := f.hasFDerivAt.comp_hasDerivAt t (runR_deriv X Y t)
    rw [← a ⁅X,runR X t Y⁆]
    exact d.congr_of_eventuallyEq (.of_forall fun s => (a _).symm)

end JSP1045.PinkGrowth
#print axioms JSP1045.PinkGrowth.adjointFlow
