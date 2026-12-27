import JSP1045.PinkPolarHalf
import JSP1045.PinkJacobiMap
import JSP1045.PinkJacobiSize

/-! Raw theta vectors represent the same projective points as the
holomorphic blocks. They are continuous globally and holomorphic on
horizontal slices, where the real vectors and central phases are fixed. -/
noncomputable section
namespace JSP1045.PinkBridge
open OAI.AlgebraicGeometry.ZilberPink Pink Pink.PointedDomain
open OAI.NumberTheory.Transcendence Groups Matrix QGrp Hodge Analytic
open AlgebraicGeometry.PSpace Exponential.Siegel ThetaSpace Filter Set Topology
open scoped Plot Matrix.Norms.Elementwise MixedTate.Jets
open JSP1045.Jacobi

namespace PolarOrigin
variable {m : PointedDomain} (O : PolarOrigin m) {p : Middle m} {A : PolarFamily p}
    (D : ∀ i, DarbouxChart (A.form i)) [BasisBounds.{0}] (G : Grid (D none).g)

def middleRaw (i : Option (PairIndex m)) (x : m.dom) (j : G.I) :=
  thetaF j.val.vec ((D i).tau x) (O.w (D i) x)

def centerRaw (l : PairIndex m) (x : m.dom) (i : Bool × G.I × G.I) :=
  O.rawBlock D l.1 l.2 x i.2.1.val.vec i.2.2.val.vec i.1

theorem rep_middleRaw (i) (x : m.dom) :
    Rep (O.middleMap D G x i) (O.middleRaw D G i x) := by
  have e : O.middleRaw D G i x =
      expi (thetaQuad ((D i).tau x) (O.w (D i) x)) • thetaVec G (O.setPoint D i x) := by
    funext j
    rw [middleRaw,thetaF_vec]
    rfl
  rw [e]
  exact CP.rep_smul (CP.rep_proj (thetaVec_ne G ((D i).siegel (A.pos i x)) (O.z (D i) x)))
    (Complex.exp_ne_zero _)

theorem rep_centerRaw (l) (x : m.dom) :
    Rep (O.centralMap D G x l) (O.centerRaw D G l x) := by
  have e : O.centerRaw D G l x = expi (thetaQuad ((D none).tau x) (O.w (D none) x)) •
      O.two D G x l := funext fun i => O.raw_eq_block D l.1 l.2 x _ _ _
  rw [e]
  exact CP.rep_smul (CP.rep_proj (O.two_ne D G x l)) (Complex.exp_ne_zero _)

section
open scoped RealApproximation Matrix.Norms.Operator
theorem continuous_middle (p : Middle m) : Continuous (O.middle p) :=
  p.π.continuous_of_finiteDimensional.comp (O.continuous_T.sub continuous_const)

theorem continuous_center : Continuous O.center :=
  continuous_subtype_val.comp
    ((depth O.θ).continuous_of_finiteDimensional.comp (O.continuous_T.sub continuous_const))

end

theorem continuous_w {i} (b : DarbouxChart (A.form i)) : Continuous (O.w b) :=
  b.right.mulVecLin.continuous_of_finiteDimensional.comp (O.continuous_middle p)

theorem continuous_middleRaw (i) : Continuous (O.middleRaw D G i) := by
  refine continuous_iff_continuousAt.mpr fun x => continuousAt_pi.mpr fun j => ?_
  exact (joint_F ((D i).siegel (A.pos i x)) j.val.vec (O.w (D i) x)).continuousAt.comp
    (f := fun y => ((D i).tau y,O.w (D i) y))
    (((D i).hol_tau x).continuousAt.prodMk (O.continuous_w (D i)).continuousAt)

lemma hol_null_raw (i) (u : TChar (D none).g) (x : m.dom) :
    HolAt (fun y => thetaF u.vec ((D i).tau y) 0) x := by
  simp only [thetaF_const]; exact hol_null D i u x

theorem continuous_centerRaw (l) : Continuous (O.centerRaw D G l) := by
  have c : Continuous (fun x => expi (O.center x l.1 l.2)) :=
    (continuous_const.mul ((continuous_apply l.2).comp
      ((continuous_apply l.1).comp O.continuous_center))).cexp
  refine continuous_iff_continuousAt.mpr fun x => continuousAt_pi.mpr ?_
  rintro ⟨(_|_),u,v⟩
  · exact ((continuous_apply u).comp (O.continuous_middleRaw D G none)).continuousAt.mul
      (hol_null_raw D (some l) v.val x).continuousAt
  · exact (c.continuousAt.mul ((continuous_apply v).comp (O.continuous_middleRaw D G (some l))).continuousAt).mul
      (hol_null_raw D none u.val x).continuousAt

variable {Y : Type} [TopologicalSpace Y] [Plots Y] {x : m.dom} {a : Y → m.dom} {y : Y}

theorem w_fixed {i} (d : DarbouxChart (A.form i)) {z : m.dom}
    (e : O.T z = O.T x) : O.w d z = O.w d x := by rw [w,middle,t,e]; rfl

theorem center_fixed {z : m.dom}
    (e : O.T z = O.T x) : O.center z = O.center x := by rw [center,t,e]; rfl

theorem hol_middleRaw (i) (e : ∀ u, O.T (a u) = O.T x) (h : HolAt a y) :
    HolAt (O.middleRaw D G i ∘ a) y := by
  refine regAt_pi.mpr fun j => ?_
  have k := holAt_of_analyticAt (joint_F ((D i).siegel (A.pos i (a y))) j.val.vec (O.w (D i) x))
  refine (k.comp (f := fun u => ((D i).tau (a u),O.w (D i) x))
    ((((D i).hol_tau _).comp h).prodMk regAt_const)).congr ?_
  exact .of_forall fun u => by
    simp only [Function.comp_apply,middleRaw,O.w_fixed (D i) (e u)]
    rfl

theorem hol_centerRaw (l) (e : ∀ u, O.T (a u) = O.T x) (h : HolAt a y) :
    HolAt (O.centerRaw D G l ∘ a) y := by
  have c : HolAt (fun u => expi (O.center (a u) l.1 l.2)) y := by
    apply (regAt_const (c := expi (O.center x l.1 l.2))).congr
    exact .of_forall fun u => by simp only [O.center_fixed (e u)]
  refine regAt_pi.mpr ?_
  rintro ⟨(_|_),u,v⟩
  · exact ((O.hol_middleRaw D G none e h).apply u).mul
      ((hol_null_raw D (some l) v.val _).comp h)
  · exact (c.mul ((O.hol_middleRaw D G (some l) e h).apply v)).mul
      ((hol_null_raw D none u.val _).comp h)

end PolarOrigin
#print axioms PolarOrigin.rep_middleRaw
#print axioms PolarOrigin.rep_centerRaw
#print axioms PolarOrigin.continuous_middleRaw
#print axioms PolarOrigin.continuous_centerRaw
#print axioms PolarOrigin.hol_middleRaw
#print axioms PolarOrigin.hol_centerRaw
end JSP1045.PinkBridge
