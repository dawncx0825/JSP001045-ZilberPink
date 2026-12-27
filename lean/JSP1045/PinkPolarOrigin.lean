import JSP1045.PinkPolarBracket
import OAI.AlgebraicGeometry.ZilberPink.Pink.LieCentralizers
import OAI.AlgebraicGeometry.ZilberPink.Pink.ToricComponents
import OAI.NumberTheory.Transcendence.Groups.Lie.Nil

/-! A rational origin common to all points, and separation in the radical
over the reductive quotient. -/
noncomputable section
namespace JSP1045.PinkBridge
open OAI.AlgebraicGeometry.ZilberPink Pink Pink.PointedDomain
open OAI.NumberTheory.Transcendence Groups Matrix QGrp Hodge
attribute [local instance 100] LieRing.ofAssociativeRing

structure PolarOrigin (m : PointedDomain) where
  θ : m.P.lie
  euler : Euler m.D.stain θ
  rat (σ) : m.P.lieGal σ θ = θ
  T : m.dom → m.P.lie
  gap (x) : T x - θ ∈ m.P.unipRad.skin
  fixed (x s) : m.P.ad (m.h x s) (T x) = T x
  real (x) : m.P.lieGal cc (T x) - T x ∈ m.D.stain.skin

theorem polar_origin (m : PointedDomain) : Nonempty (PolarOrigin m) := by
  obtain ⟨θ,e,r⟩ := (m.D.varnish m.p).euler
  choose T gap fixed real using fun x : m.dom => (m.D.varnish x.val).origin e (r cc)
  exact ⟨⟨θ,e,r,T,gap,fixed,real⟩⟩

namespace PolarOrigin
variable {m : PointedDomain} (O : PolarOrigin m)

def atPoint (x : m.dom) : EulerSplitting (m.h x) m.D.stain :=
  ⟨m.D.varnish x.val,O.θ,O.euler,O.rat,O.T x,O.gap x,O.fixed x,O.real x⟩

abbrev t (x : m.dom) := O.T x - O.θ
abbrev Δ (g : m.P) := m.P.ad g O.θ - O.θ

lemma Δ_mem (g) : O.Δ g ∈ m.P.unipRad.skin := O.euler.diff m.D.conn g

theorem unique (x : m.dom) (Y : m.P.lie) (gap : Y - O.θ ∈ m.P.unipRad.skin)
    (fixed : ∀ s, m.P.ad (m.h x s) Y = Y) : O.T x = Y := by
  apply sub_eq_zero.mp
  have v := m.D.varnish x.val
  have w : O.T x - Y ∈ m.P.unipRad.skin := by
    simpa only [sub_sub_sub_cancel_right] using sub_mem (O.gap x) gap
  rw [← v.middle] at w
  apply Submodule.disjoint_def.mp ((m.h x).adj.band_disjoint 0) _ _ w
  apply ((m.h x).adj.mem_band ..).mpr
  intro z
  change m.P.ad (m.h x (z,z)) (O.T x - Y) = _
  rw [map_sub,O.fixed,fixed,neg_zero,zpow_zero,one_smul]

theorem move_T {g} (hg : g ∈ m.moves) (x : m.dom) :
    O.T (m.act g x) = m.P.ad g (O.T x) := by
  apply O.unique
  · have h := add_mem ((m.P.rind_drop.normal.ad_skin g _).mpr (O.gap x)) (O.Δ_mem g)
    simpa only [map_sub,Δ,sub_add_sub_cancel] using h
  · intro s
    rw [h_act hg,← Module.End.mul_apply,← map_mul,inv_mul_cancel_right,
      map_mul,Module.End.mul_apply,O.fixed]

theorem move_t {g} (hg : g ∈ m.moves) (x : m.dom) :
    O.t (m.act g x) = O.Δ g + m.P.ad g (O.t x) := by
  rw [t,O.move_T hg,t,map_sub,Δ]; abel

theorem no_radical_stabilizer (x : m.dom) {g : m.P}
    (hg : g ∈ m.P.unipRad.inside) (fixed : m.P.ad g (O.T x) = O.T x) : g = 1 := by
  obtain ⟨a,rfl⟩ := (m.P.unipRad.mem_iff g).mp hg
  let X := m.P.rind_drop.log a
  have hx : X ∈ m.P.unipRad.skin := m.P.rind_drop.log_mem a
  have comm : ⁅X,O.T x⁆ = 0 := (keep_lie _ _).mp
    ((keep_closed _).nilLog_mem ((mem_keep _ _).mpr fixed) (m.P.rind_drop.unip' a))
  have dep : depth (O.T x) X = -X := by rw [depth_eq,← lie_skew,comm,neg_zero,zero_add]
  have hz : X ∈ m.D.stain.skin := by
    have h : depth (O.T x) X ∈ m.D.stain.skin := (O.atPoint x).dmem hx
    rwa [dep,neg_mem_iff] at h
  have e := (m.D.varnish m.p).bracket_u (O.gap x) hz
  rw [sub_lie,← lie_skew,comm,neg_zero,zero_sub,neg_eq_zero] at e
  have zero : X = 0 := O.euler.no_comm hx (by rw [← lie_skew,e,neg_zero])
  exact (m.P.rind_drop.ex_log a).symm.trans ((congrArg m.P.ex zero).trans m.P.ex_zero)

variable (p : Middle m)

def middle (x : m.dom) := p.π (O.t x)
def center (x : m.dom) := (depth O.θ (O.t x)).val

theorem middle_real (x) : IsRationalPoint ℝ (O.middle p x) := (O.atPoint x).middle_real p

theorem separates {R : QGrp} {q : m.P.Hom R} (hq : q.RQ)
    {x y : m.dom} (pure : (m.h x).map q = (m.h y).map q)
    (v : O.middle p x = O.middle p y) (c : O.center x = O.center y) :
    m.h x = m.h y := by
  have e : O.t x = O.t y :=
    PolarFamily.embed_inj (p := p) O.euler (O.gap x) (O.gap y) (Prod.ext v c)
  have te : O.T x = O.T y := sub_left_inj.mp e
  apply Hodge.ext
  apply MonoidHom.ext
  intro s
  apply inv_mul_eq_one.mp
  apply O.no_radical_stabilizer x
  · exact (QGrp.Hom.QuotientBy.eq_iff (S := m.P.unipRad) hq _ _).mp
      (congrArg (fun k : Hodge R => k s) pure)
  · rw [map_mul,Module.End.mul_apply,te,O.fixed,← te]
    calc m.P.ad (m.h x s)⁻¹ (O.T x)
          = m.P.ad (m.h x s)⁻¹ (m.P.ad (m.h x s) (O.T x)) := by rw [O.fixed]
      _ = _ := by rw [← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one]; rfl

end PolarOrigin
#print axioms PolarOrigin.separates
#print axioms PolarOrigin.move_t
end JSP1045.PinkBridge
