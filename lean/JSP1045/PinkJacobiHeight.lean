import JSP1045.PinkJacobiBalance
import JSP1045.PinkJacobiFibre
import JSP1045.PinkJacobiSize

/-! The logarithm of the projective ratio recovers the imaginary
part of each central coordinate from middle and pure coordinates. -/
noncomputable section
namespace JSP1045.PinkBridge
open OAI.AlgebraicGeometry.ZilberPink Pink Pink.PointedDomain
open OAI.NumberTheory.Transcendence Groups Matrix QGrp Hodge Analytic
open AlgebraicGeometry.PSpace Exponential.Siegel ThetaSpace Filter Set Topology
open scoped Plot Matrix.Norms.Elementwise MixedTate.Jets
open JSP1045.Jacobi

private lemma phase_size (z : ℂ) :
    Real.log ‖expi z‖ = -Real.pi * z.im := by
  rw [expi,Complex.norm_exp,Real.log_exp]
  simp [Complex.mul_re,Complex.mul_im]

namespace PolarOrigin
variable {m : PointedDomain} (O : PolarOrigin m) {p : Middle m} {A : PolarFamily p}
    (D : ∀ i, DarbouxChart (A.form i)) [BasisBounds.{0}] (G : Grid (D none).g)

def dataAt (i : Option (PairIndex m)) (x : m.dom) (v : p.V) : State (D none).g :=
  ((D i).tau x,(D i).right *ᵥ v)

def normalSize (l : PairIndex m) (x : m.dom) (v : p.V) :=
  logRatio G (dataAt D none x v) (dataAt D (some l) x v)

theorem center_im (l : PairIndex m) (x : m.dom) :
    (O.center x l.1 l.2).im =
      (normalSize D G l x (O.middle p x) - Real.log (balance (O.centralMap D G x l))) /
        Real.pi := by
  let a := dataAt D none x (O.middle p x)
  let b := dataAt D (some l) x (O.middle p x)
  let c := O.center x l.1 l.2
  let v (i : BlockIndex G.I) :=
    O.rawBlock D l.1 l.2 x i.2.1.val.vec i.2.2.val.vec i.1
  have hv : Rep (O.centralMap D G x l) v := by
    let z := expi (thetaQuad ((D none).tau x) (O.w (D none) x))
    have e : v = z • O.two D G x l := funext fun i => O.raw_eq_block D l.1 l.2 x _ _ _
    rw [e]
    exact CP.rep_smul (CP.rep_proj (O.two_ne D G x l)) (Complex.exp_ne_zero _)
  have e0 : blockNorm v false = ‖dist0 G a b‖ := rfl
  have e1 : blockNorm v true = ‖expi c‖ * ‖dist1 G a b‖ := by
    rw [← norm_smul]
    apply congrArg norm
    funext i
    change expi c * _ * _ = expi c * (_ * _)
    rw [mul_assoc]
    rfl
  have e : balance (O.centralMap D G x l) = ‖expi c‖ * (‖dist1 G a b‖ / ‖dist0 G a b‖) := by
    rw [balance_eq hv,e1,e0,mul_div_assoc]
  obtain ⟨h0,h1⟩ := dist_pos G (x := a) (y := b)
    ((D none).siegel (A.pos none x)) ((D (some l)).siegel (A.pos (some l) x))
  have nn : ‖expi c‖ ≠ 0 := norm_ne_zero_iff.mpr (Complex.exp_ne_zero _)
  rw [e,Real.log_mul nn (div_pos h1 h0).ne',
    phase_size,eq_div_iff Real.pi_ne_zero]
  change c.im * Real.pi = logRatio G a b - (-Real.pi * c.im + logRatio G a b)
  ring

end PolarOrigin
end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.PolarOrigin.center_im
