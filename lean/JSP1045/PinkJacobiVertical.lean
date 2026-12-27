import JSP1045.PinkPolarFactor
import JSP1045.PinkPolarSink
import JSP1045.PinkJacobiTravel
import JSP1045.PinkJacobiDamping

noncomputable section
namespace JSP1045.PinkBridge.PolarOrigin
open OAI.AlgebraicGeometry.ZilberPink Pink Pink.PointedDomain
open OAI.NumberTheory.Transcendence Groups Matrix QGrp Hodge Analytic
open Exponential.Siegel ThetaSpace Filter Set Topology
open scoped Plot Matrix.Norms.Elementwise MixedTate.Jets ComplexConjugate
open JSP1045.Jacobi JSP1045.PinkGrowth

variable {m n : PointedDomain} (O : PolarOrigin m) {p : Middle m} {A : PolarFamily p}
    (D : ∀ i, DarbouxChart (A.form i)) [BasisBounds.{0}] (G : Grid (D none).g)
    {q : m.Hom n} {X : m.P.lie}

def rate (l : PairIndex m) (X : m.P.lie) := -2 * Real.pi * (X.val l.1 l.2).im

lemma spike_phase (l : PairIndex m) (x : m.dom) (hX : X ∈ m.D.stain.skin)
    (a : m.P.lieCc X = -X) (z : ℂ) :
    expi (O.center (spike x X z) l.1 l.2) =
      Complex.exp ((rate l X : ℂ) * (z - 1)) * expi (O.center x l.1 l.2) := by
  have c : conj (X.val l.1 l.2) = -(X.val l.1 l.2) :=
    congrArg (fun t : m.P.lie => t.val l.1 l.2) a
  have u : (X.val l.1 l.2).re = 0 := by
    have v := congrArg Complex.re c
    rw [Complex.conj_re,Complex.neg_re] at v
    linarith
  have h : Complex.I * X.val l.1 l.2 = -((X.val l.1 l.2).im : ℂ) := by
    apply Complex.ext <;> simp [u]
  rw [O.spike_center _ hX,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    expi,expi,← Complex.exp_add]
  apply congrArg Complex.exp
  simp only [rate,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_ofNat]
  linear_combination (2 * (Real.pi : ℂ) * (z - 1)) * h

lemma spike_weight (hq : q.φ.RQ) (i) (x : m.dom) (hX : X ∈ m.D.stain.skin) (z : ℂ) :
    weight D i (spike x X z) = weight D i x := by
  rw [weight,weight,(D i).tau_eq_of_pure q hq (spike_pure hq _ hX _)]

lemma middle_vertical_travel (hq : q.φ.RQ) (i) (x : m.dom) (hX : X ∈ m.D.stain.skin) :
    Travel (O.middleRaw D G i) (weight D i) (spike x X) 1 := by
  refine Travel.of_const _ _ (x := x) (fun z => ?_) (spike_weight D hq i x hX)
  funext j
  rw [middleRaw,middleRaw,(D i).tau_eq_of_pure q hq (spike_pure hq _ hX _),w,w,
    O.spike_middle p _ hX]

theorem vertical_center (hq : q.φ.RQ) (l : PairIndex m) (x : m.dom)
    (hX : X ∈ m.D.stain.skin) (a : m.P.lieCc X = -X) :
    Travel (O.centerRaw D G l) (weight D none * weight D (some l)) (spike x X)
      (Real.exp |rate l X|) := by
  let r := rate l X
  refine ⟨(Real.exp_pos _).le,damp r,damp_one r,?_,fun t => ?_⟩
  · have ht (i) (z : ℂ) : (D i).tau (spike x X z) = (D i).tau x :=
      (D i).tau_eq_of_pure q hq (spike_pure hq _ hX _)
    have hw (i) (z : ℂ) : O.w (D i) (spike x X z) = O.w (D i) x := by
      rw [w,w,O.spike_middle p _ hX]
    rintro ⟨(_|_),u,v⟩
    · simp only [centerRaw,rawBlock,ht,hw]
      exact (slow_damp r).mul (Slow.const _)
    · have s := (slow_both r).mul (Slow.const (O.centerRaw D G l x (true,u,v)))
      simp only [centerRaw,rawBlock,ht,hw,O.spike_phase l x hX a,mul_assoc,r] at s ⊢
      exact s
  · simp only [damp_norm,Pi.mul_apply,spike_weight D hq _ x hX,r,le_refl]

section
open scoped RealApproximation Matrix.Norms.Operator PointedDomain
lemma cost_continuous (l : PairIndex m) :
    Continuous (fun X : m.P.lie => Real.exp |rate l X|) := by
  have h := (continuous_apply_apply l.1 l.2).comp m.P.incL.continuous
  exact (continuous_const.mul (Complex.continuous_im.comp h)).abs.rexp
end

end JSP1045.PinkBridge.PolarOrigin
#print axioms JSP1045.PinkBridge.PolarOrigin.middle_vertical_travel
#print axioms JSP1045.PinkBridge.PolarOrigin.vertical_center
#print axioms JSP1045.PinkBridge.PolarOrigin.cost_continuous
