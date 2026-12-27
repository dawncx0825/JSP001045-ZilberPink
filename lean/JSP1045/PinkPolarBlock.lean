import JSP1045.PinkPolarTheta
import OAI.NumberTheory.Transcendence.MixedTate.Jets.Model
import OAI.NumberTheory.Transcendence.Exponential.Siegel.ThetaAnalytic

/-! Two holomorphic blocks with a common multiplier. -/
noncomputable section
namespace JSP1045.PinkBridge
open OAI.AlgebraicGeometry.ZilberPink Pink Pink.PointedDomain
open OAI.NumberTheory.Transcendence Groups Matrix QGrp Hodge Analytic
open Exponential.Siegel Filter Set Topology
open scoped Plot Matrix.Norms.Elementwise MixedTate.Jets
attribute [local instance 100] LieRing.ofAssociativeRing

namespace PolarOrigin
variable {m : PointedDomain} (O : PolarOrigin m) {p : Middle m} {A : PolarFamily p}
    (D : ∀ i, DarbouxChart (A.form i))

def block (j k : m.P.n) (x : m.dom) (u v : TChar (D none).g) : Bool → ℂ
  | false => θχ u ((D none).tau x) (O.z (D none) x) *
      θ₀ v ((D (some (j,k))).tau x)
  | true => expi (O.corrected D j k x) *
      θχ v ((D (some (j,k))).tau x) (O.z (D (some (j,k))) x) *
      θ₀ u ((D none).tau x)

theorem raw_eq_block (j k : m.P.n) (x : m.dom) (u v : TChar (D none).g) (q) :
    O.rawBlock D j k x u.vec v.vec q =
      expi (thetaQuad ((D none).tau x) (O.w (D none) x)) * O.block D j k x u v q := by
  cases q
  · rw [rawBlock,thetaF_const,thetaF_vec,block,z,mul_assoc]
  · rw [rawBlock,thetaF_const,thetaF_vec,block,z,corrected]
    have eq (a b c : ℂ) : expi c * expi (a+b-c) = expi a * expi b := by
      rw [← expi_add,← expi_add,add_sub_cancel]
    simp only [← mul_assoc,eq]

private lemma hol_exp {X : Type} [TopologicalSpace X] [Plots X]
    {x : X} {f : X → ℂ} (h : HolAt f x) : HolAt (fun y => expi (f y)) x :=
  (holAt_of_analyticAt (show AnalyticAt ℂ expi (f x) from
    (analyticAt_const.mul analyticAt_id).cexp)).comp (f := f) h

lemma hol_value (i) (u : TChar (D none).g) (x : m.dom) :
    HolAt (fun y => θχ u ((D i).tau y) (O.z (D i) y)) x :=
  (holAt_of_analyticAt (((D i).siegel (A.pos i x)).analyticAt_θχ_uncurry u (O.z (D i) x))).comp
    (f := fun y => ((D i).tau y, O.z (D i) y)) (((D i).hol_tau x).prodMk (O.hol_z (D i) x))

lemma hol_null (i) (u : TChar (D none).g) (x : m.dom) :
    HolAt (fun y => θ₀ u ((D i).tau y)) x :=
  (holAt_of_analyticAt (((D i).siegel (A.pos i x)).analyticAt_θ₀ u)).comp (f := (D i).tau) ((D i).hol_tau x)

theorem hol_block (j k : m.P.n) (u v : TChar (D none).g) (q) (x : m.dom) :
    HolAt (fun y => O.block D j k y u v q) x := by
  cases q
  · exact (O.hol_value D none u x).mul (hol_null D (some (j,k)) v x)
  · exact ((hol_exp (O.hol_corrected D j k x)).mul
      (O.hol_value D (some (j,k)) v x)).mul (hol_null D none u x)

theorem block_level (N : ℕ) (hN : N ≠ 0) {U : Set m.P.af} (hu : U ∈ 𝓝 1) :
    ∃ K : m.Level, DefinedOver.LevelNeat K.val ∧ (K.val : Set m.P.af) ⊆ U ∧
      ∀ g ∈ m.Gamma K, ∀ x : m.dom, ∀ j k : m.P.n,
        ∃ l : ℂ, l ≠ 0 ∧ ∀ u v : TChar (D none).g,
          Exponential.Siegel.Level N u.vec → Exponential.Siegel.Level N v.vec →
          ∀ q, O.block D j k (m.act g x) u v q = l * O.block D j k x u v q := by
  obtain ⟨K,nk,hk,e⟩ := O.multipliers D N hN hu
  refine ⟨K,nk,hk,?_⟩
  intro g hg x j k
  obtain ⟨hs,r⟩ := e g hg
  obtain ⟨c,hc⟩ := r x
  obtain ⟨l,hl,f⟩ := O.raw_law D (neat_polar m K nk hg) hs hc j k
  let a (t) := expi (thetaQuad ((D none).tau t) (O.w (D none) t))
  have h (t) : a t ≠ 0 := Complex.exp_ne_zero _
  refine ⟨(a (m.act g x))⁻¹ * (l * a x),mul_ne_zero (inv_ne_zero (h _)) (mul_ne_zero hl (h _)),?_⟩
  intro u v hu hv q
  have eq := f u.vec v.vec hu hv q
  rw [O.raw_eq_block,O.raw_eq_block] at eq
  rw [mul_assoc,mul_assoc,← eq]
  exact (inv_mul_cancel_left₀ (h _) _).symm

end PolarOrigin
#print axioms PolarOrigin.hol_block
#print axioms PolarOrigin.block_level
end JSP1045.PinkBridge
