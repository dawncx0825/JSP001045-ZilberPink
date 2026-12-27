import JSP1045.PinkPolarInfinitesimal
import JSP1045.PinkPolarAction

/-! Explicit translations in the two vertical layers, without passing to
a quotient of the analytic domain. -/
noncomputable section
namespace JSP1045.PinkBridge
open OAI.AlgebraicGeometry.ZilberPink Pink Pink.PointedDomain
open OAI.NumberTheory.Transcendence Groups Matrix QGrp Hodge Analytic
open Filter Set Topology
open scoped RealApproximation Matrix.Norms.Operator Satin Plot
attribute [local instance 100] LieRing.ofAssociativeRing

namespace PolarOrigin
variable {m n : PointedDomain} (O : PolarOrigin m) {p : Middle m}
    {q : m.Hom n} {X : m.P.lie}

private lemma fixed_exp {Y Z : m.P.lie} (e : ⁅Y,Z⁆ = 0) : m.P.ad (m.P.ex Y) Z = Z := by
  have c : Commute Y.val Z.val := sub_eq_zero.mp (congrArg Subtype.val e)
  have c' : Commute (m.P.mat (m.P.ex Y)) Z.val := c.exp_left
  apply Subtype.ext
  rw [m.P.ad_val,c'.eq,mul_assoc,← m.P.mat_mul,mul_inv_cancel,m.P.mat_one,mul_one]

lemma vertical_deriv (x : m.dom) (hw : X ∈ m.P.unipRad.skin) (t : ℂ) :
    HasDerivAt (fun s : ℂ => O.mobile x (m.P.ex (s • X))) ⁅X,O.T x⁆ t := by
  have c : ⁅X,⁅X,O.T x⁆⁆ = 0 := by
    have b := (m.D.varnish m.p).bracket_u hw ((O.atPoint x).dmem hw)
    change ⁅X,depth (O.T x) X⁆ = 0 at b
    rwa [depth_eq,lie_neg,lie_add,lie_self,add_zero,← lie_skew (O.T x) X,lie_neg,neg_neg] at b
  have u := polar_linear (O.mobile_derivative x X) (m.P.ad (m.P.ex (t • X)))
  rw [fixed_exp (m := m) (by rw [smul_lie,c,smul_zero])] at u
  have d := (u.add_const (O.Δ (m.P.ex (t • X))))
  have e : HasDerivAt
      (fun z : ℂ => O.mobile x (m.P.ex ((t+z) • X))) ⁅X,O.T x⁆ 0 := by
    refine d.congr_of_eventuallyEq (.of_forall fun z => ?_)
    dsimp only
    rw [m.P.ex_add_scalar,mobile,mobile,Δ,map_mul,Module.End.mul_apply,map_sub,
      sub_add_sub_cancel]
  simpa only [Function.comp_def,add_comm t,sub_add_cancel] using! (HasDerivAt.comp_sub_const t t
    (by rw [sub_self]; exact e : HasDerivAt
      (fun z : ℂ => O.mobile x (m.P.ex ((t+z) • X))) ⁅X,O.T x⁆ (t-t)))

theorem vertical_T (x : m.dom) (hw : X ∈ m.P.unipRad.skin) :
    m.P.ad (m.P.ex X) (O.T x) = O.T x + (X + depth (O.T x) X) := by
  have h (t : ℂ) : HasDerivAt
      (fun z : ℂ => O.mobile x (m.P.ex (z • X)) - z • ⁅X,O.T x⁆) 0 t := by
    have u := (O.vertical_deriv x hw t).sub ((hasDerivAt_id' t).smul_const ⁅X,O.T x⁆)
    rw [one_smul,sub_self] at u
    exact u
  have e := is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt) (fun t => (h t).deriv) 1 0
  simp only [mobile,one_smul,zero_smul,m.P.ex_zero,map_one,Module.End.one_apply,sub_zero] at e
  rw [depth_eq,← lie_skew]
  calc
    _ = m.P.ad (m.P.ex X) (O.T x) - O.θ - ⁅X,O.T x⁆ + ⁅X,O.T x⁆ + O.θ := by abel
    _ = _ := by rw [e]; abel

theorem vertical_middle_shift (p : Middle m) (x : m.dom) (hw : X ∈ m.P.unipRad.skin)
    (hn : m.P.ex X ∈ m.moves) :
    O.middle p (m.act (m.P.ex X) x) = O.middle p x + p.π X := by
  rw [middle,t,O.move_T hn,O.vertical_T x hw,add_sub_right_comm,map_add,map_add,
    p.π_zero (show depth (O.T x) X ∈ m.D.stain.skin from (O.atPoint x).dmem hw),add_zero]
  rfl

theorem vertical_pure (hq : q.φ.RQ) (x : m.dom) (hw : X ∈ m.P.unipRad.skin)
    (hn : m.P.ex X ∈ m.moves) :
    q.onDom (m.act (m.P.ex X) x) = q.onDom x := by
  rw [q.act hn,q.φ.map_ex,(Hom.QuotientBy.d_eq_zero (S := m.P.unipRad) hq _).mpr hw,
    n.P.ex_zero]
  exact act_one _

theorem vertical_center_T (x : m.dom) (hu : X ∈ m.D.stain.skin)
    (hn : m.P.ex X ∈ m.moves) :
    O.T (m.act (m.P.ex X) x) = O.T x + (X + X) := by
  rw [O.move_T hn,O.vertical_T x (QSub.skin_mono m.D.drop.le hu),
    depth_shift (O.T x) O.θ,O.euler.depth_u hu,
    (m.D.varnish m.p).bracket_u (by rw [← neg_sub]; exact neg_mem (O.gap x)) hu,zero_add]

theorem vertical_center_shift (x : m.dom) (hu : X ∈ m.D.stain.skin)
    (hn : m.P.ex X ∈ m.moves) :
    O.center (m.act (m.P.ex X) x) = O.center x + (X.val + X.val) := by
  rw [center,t,O.vertical_center_T x hu hn,add_sub_right_comm,map_add,map_add,O.euler.depth_u hu]
  rfl

end PolarOrigin
#print axioms PolarOrigin.vertical_middle_shift
#print axioms PolarOrigin.vertical_center_shift
#print axioms PolarOrigin.vertical_pure
end JSP1045.PinkBridge
