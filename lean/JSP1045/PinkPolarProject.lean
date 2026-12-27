import JSP1045.PinkPolarWeight

/-! Continuous retraction to a horizontal slice, using an explicit element
of the unipotent radical with prescribed action on the Euler element. -/
noncomputable section
namespace JSP1045.PinkBridge
open OAI.AlgebraicGeometry.ZilberPink Pink Pink.PointedDomain
open OAI.NumberTheory.Transcendence Groups Matrix QGrp Hodge Analytic
open Filter Set Topology
open scoped RealApproximation Matrix.Norms.Operator PointedDomain
attribute [local instance 100] LieRing.ofAssociativeRing

namespace PolarOrigin
variable {m n : PointedDomain} (O : PolarOrigin m) {q : m.Hom n}

theorem continuous_T : Continuous O.T := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have c : Continuous (fun g => m.P.ad g (O.T x)) := by
    apply continuous_induced_rng.mpr
    change Continuous (fun g => (m.P.ad g (O.T x)).val)
    simp only [QGrp.ad_val]
    exact (m.P.continuous_mat.mul continuous_const).mul (m.P.continuous_mat.comp continuous_inv)
  have h := (c.tendsto 1).comp (stride_tendsto x)
  rw [map_one,Module.End.one_apply] at h
  apply h.congr'
  filter_upwards [stride_act x] with y hy
  exact (O.move_T (m.warm_moves (stride_warm x y)) x).symm.trans (congrArg O.T hy)

def offset (x y : m.dom) :=
  O.T x - O.T y - (2⁻¹ : ℂ) • depth (O.T x) (O.T x - O.T y)

lemma offset_mem (x y : m.dom) :
    O.offset x y ∈ m.P.unipRad.skin ∧ m.P.ex (O.offset x y) ∈ m.moves ∧
      O.offset x y + depth (O.T y) (O.offset x y) = O.T x - O.T y := by
  have w := sub_mem (O.gap x) (O.gap y)
  rw [sub_sub_sub_cancel_right] at w
  have u : depth (O.T x) (O.T x - O.T y) ∈ m.D.stain.skin := (O.atPoint x).dmem w
  have uc := m.D.stain.skin.smul_mem (2⁻¹ : ℂ) u
  refine ⟨sub_mem w (QSub.skin_mono m.D.drop.le uc),m.steam.ex ?_,?_⟩
  · apply sub_mem _ (m.D.stain.steamL_skin uc)
    rw [m.D.stain.mem_steamL,map_sub]
    change O.T x - O.T y - (m.P.lieGal cc (O.T x) - m.P.lieGal cc (O.T y)) ∈ _
    convert sub_mem (O.real y) (O.real x) using 1
    abel
  · have du : depth (O.T y) (depth (O.T x) (O.T x - O.T y)) =
        depth (O.T x) (O.T x - O.T y) := by
      rw [depth_shift (O.T y) O.θ,O.euler.depth_u u,
        (m.D.varnish m.p).bracket_u (by rw [← neg_sub]; exact neg_mem (O.gap y)) u,zero_add]
    rw [offset,map_sub (depth (O.T y)),map_smul,du,depth_shift (O.T y) (O.T x),lie_self,zero_add,
      sub_add_sub_comm,← two_smul ℂ,smul_smul,mul_inv_cancel₀ (by norm_num : (2:ℂ) ≠ 0),
      one_smul,add_sub_cancel_right]

def slice (x : m.dom) : Set m.dom := {y | O.T y = O.T x}

def project (x y : m.dom) : O.slice x :=
  ⟨m.act (m.P.ex (O.offset x y)) y,by
    obtain ⟨hw,hm,he⟩ := O.offset_mem x y
    change O.T _ = O.T x
    rw [O.move_T hm,O.vertical_T y hw,he,add_sub_cancel]⟩

theorem continuous_project (x : m.dom) : Continuous (O.project x) := by
  have := m.continuous_act
  have d : Continuous (fun y => O.T x - O.T y) := continuous_const.sub O.continuous_T
  have off : Continuous (O.offset x) :=
    d.sub (((depth (O.T x)).continuous_of_finiteDimensional.comp d).const_smul (2⁻¹:ℂ))
  let g (y : m.dom) : m.moves := ⟨m.P.ex (O.offset x y),(O.offset_mem x y).2.1⟩
  have hg : Continuous g := (m.P.continuous_ex.comp off).subtype_mk _
  exact (hg.smul continuous_id).subtype_mk _

theorem project_self {x} (y : O.slice x) : O.project x y = y := by
  apply Subtype.ext
  change m.act (m.P.ex _) _ = _
  rw [offset,show O.T y = O.T x from y.property,sub_self,map_zero,smul_zero,
    sub_zero,m.P.ex_zero,act_one]

theorem project_pure (hq : q.φ.RQ) (x y : m.dom) :
    q.onDom (O.project x y) = q.onDom y :=
  vertical_pure hq y (O.offset_mem x y).1 (O.offset_mem x y).2.1

end PolarOrigin
#print axioms PolarOrigin.continuous_project
#print axioms PolarOrigin.project_pure
end JSP1045.PinkBridge
