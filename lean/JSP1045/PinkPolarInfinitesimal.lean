import JSP1045.PinkPolarFlag
import OAI.AlgebraicGeometry.ZilberPink.Pink.NegativeExponential
import OAI.AlgebraicGeometry.ZilberPink.Pink.LinearCharts
import OAI.NumberTheory.Transcendence.Geo.An.TangentManifold

/-! Infinitesimal separation of vertical directions in the negative flag chart. -/
noncomputable section
namespace JSP1045.PinkBridge
open OAI.AlgebraicGeometry.ZilberPink Pink Pink.PointedDomain
open OAI.NumberTheory.Transcendence Groups Matrix QGrp Hodge Analytic
open Exponential.Siegel Filter Set Topology PeriodRelations.ZetaDeterminant
open scoped Plot OAI.NumberTheory.Transcendence.PeriodRelations.ZetaDeterminant
open scoped RealApproximation Matrix.Norms.Operator Satin
attribute [local instance 100] LieRing.ofAssociativeRing

lemma polar_line {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (X : E) :
    HasDerivAt (fun t : ℂ => t • X) X 0 := by
  simpa only [one_smul] using (hasDerivAt_id' (0 : ℂ)).smul_const X

lemma polar_linear {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {c : ℂ → E} {v : E} (hc : HasDerivAt c v 0) (l : E →ₗ[ℂ] F) :
    HasDerivAt (fun t => l (c t)) (l v) 0 :=
  l.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _ hc

private lemma d_exp (G : QGrp) (X : G.lie) :
    HasDerivAt (fun t : ℂ => G.mat (G.ex (t • X))) X.val 0 :=
  by
    have h : HasFDerivAt (G.mat ∘ G.ex) G.incL ((0:ℂ) • X) := by rw [zero_smul]; exact G.deriv_ex
    exact h.comp_hasDerivAt _ (polar_line X)

private lemma d_ad (G : QGrp) (X T : G.lie) :
    HasDerivAt (fun t : ℂ => G.ad (G.ex (t • X)) T) ⁅X,T⁆ 0 := by
  obtain ⟨P,hP⟩ := LinearMap.exists_extend
    (LinearMap.id : G.lie.toSubmodule →ₗ[ℂ] G.lie)
  have hp (Y : G.lie) : P Y.val = Y := DFunLike.congr_fun hP Y
  have sub : HasDerivAt (fun t : ℂ => (G.ad (G.ex (t • X)) T).val)
      (⁅X,T⁆ : G.lie).val 0 := by
    simp only [G.ad_val,← G.ex_neg,← smul_neg]
    have e := ((d_exp G X).mul (hasDerivAt_const (0 : ℂ) T.val)).mul (d_exp G (-X))
    simp only [Pi.mul_apply,zero_smul,G.ex_zero,G.mat_one,one_mul,mul_one,mul_zero,add_zero,
      show (-X).val = -X.val from rfl,mul_neg,← sub_eq_add_neg] at e
    exact e
  simpa only [hp] using! polar_linear sub P

namespace PolarOrigin
variable {m n : PointedDomain} (O : PolarOrigin m) {p : Middle m} {A : PolarFamily p}
    {i} (b : DarbouxChart (A.form i))

theorem mobile_derivative (x : m.dom) (X : m.P.lie) :
    HasDerivAt (fun t : ℂ => O.mobile x (m.P.ex (t • X))) ⁅X,O.T x⁆ 0 :=
  (d_ad m.P X (O.T x)).sub_const O.θ

theorem vertical_middle {q : m.Hom n} (hq : q.φ.RQ) {x : m.dom} {X : black x}
    (e : q.ray x X = 0)
    (z : b.row ((m.h x).map p.rep) *ᵥ p.π ⁅X.val,O.T x⁆ = 0) :
    p.π ⁅X.val,O.T x⁆ = 0 := by
  have ed : q.φ.d X.val = 0 := congrArg Subtype.val e
  have hv : ⁅X.val,O.T x⁆ ∈ m.P.unipRad.skin :=
    (Hom.QuotientBy.d_eq_zero (S := m.P.unipRad) hq _).mp (by rw [q.φ.d.map_lie,ed,zero_lie])
  let t := Units.mk0 (2 : ℂ) (by norm_num)
  have f := b.fixed (A.pos i x) z t
  have k := p.π_ad (m.h x (t,1)) hv
  rw [stdOp_eq,m.P.ad_bracket,scale_night (m.D.varnish x.val).shape.types t X.property,
    O.fixed,smul_lie,map_smul] at k
  have eq : (2:ℂ) • p.π ⁅X.val,O.T x⁆ = p.π ⁅X.val,O.T x⁆ := k.trans f
  rw [two_smul,add_eq_left] at eq
  exact eq

theorem vertical_zero {q : m.Hom n} (hq : q.φ.RQ) {x : m.dom} {X : black x}
    (e : q.ray x X = 0) (v : p.π ⁅X.val,O.T x⁆ = 0)
    (d : (depth O.θ ⁅X.val,O.T x⁆).val = 0) : X = 0 := by
  have ed : q.φ.d X.val = 0 := congrArg Subtype.val e
  have hw := (Hom.QuotientBy.d_eq_zero (S := m.P.unipRad) hq _).mp ed
  have hv : ⁅X.val,O.T x⁆ ∈ m.P.unipRad.skin :=
    (Hom.QuotientBy.d_eq_zero (S := m.P.unipRad) hq _).mp (by rw [q.φ.d.map_lie,ed,zero_lie])
  have comm : ⁅X.val,O.T x⁆ = 0 := by
    rw [← O.euler.depth_u ((p.ker hv).mp v)]
    exact Subtype.ext d
  have dep : depth (O.T x) X.val = -X.val := by rw [depth_eq,← lie_skew,comm,neg_zero,zero_add]
  have hu : X.val ∈ m.D.stain.skin := by
    have h : depth (O.T x) X.val ∈ m.D.stain.skin := (O.atPoint x).dmem hw
    rwa [dep,neg_mem_iff] at h
  have h := (m.D.varnish m.p).bracket_u (O.gap x) hu
  rw [sub_lie,← lie_skew,comm,neg_zero,zero_sub,neg_eq_zero] at h
  exact Subtype.ext (O.euler.no_comm hw (by rw [← lie_skew,h,neg_zero]))

end PolarOrigin
#print axioms PolarOrigin.mobile_derivative
#print axioms PolarOrigin.vertical_middle
#print axioms PolarOrigin.vertical_zero
end JSP1045.PinkBridge
