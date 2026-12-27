import JSP1045.PinkPolarCongruence
import OAI.AlgebraicGeometry.ZilberPink.Pink.ComplexCharts
import OAI.NumberTheory.Transcendence.Exponential.Siegel.Family

/-! The period projection kills precisely the Hodge subspace of type (0,−1).
A complex group element carrying the flags therefore carries these kernels. -/
noncomputable section
namespace JSP1045.PinkBridge
open OAI.AlgebraicGeometry.ZilberPink Pink Pink.PointedDomain
open OAI.NumberTheory.Transcendence Groups Matrix QGrp Hodge
open Exponential.Siegel Filter Set Topology
open MixedTate.Jets (symH_val hMatrix)
attribute [local instance 100] LieRing.ofAssociativeRing

lemma drip_cancel {V : Type} [TopologicalSpace V] [T2Space V]
    [AddCommGroup V] [Module ℂ V] [ContinuousSMul ℂ V]
    {f : ℂˣ → V} {a z : V} (lim : Tendsto f drip (𝓝 a))
    (e : ∀ t : ℂˣ, (t : ℂ) • f t = z) : z = 0 := by
  have h := drip_val.smul lim
  rw [zero_smul] at h
  exact tendsto_nhds_unique tendsto_const_nhds (h.congr e)

namespace DarbouxChart
variable {n : Type} [Fintype n] [DecidableEq n] {B : Matrix n n ℂ} (b : DarbouxChart B)
    {h k : Hodge (gl n)}

def row (h : Hodge (gl n)) := W (b.period h) * b.right

theorem riff_eq (v w : n → ℂ) : riff B v w =
    -((b.right *ᵥ v) ⬝ᵥ J (Fin b.g) ℂ *ᵥ (b.right *ᵥ w)) := by
  rw [pull_dot,mulVec_mulVec,mulVec_mulVec,b.right_form,neg_mulVec,dotProduct_neg,neg_neg,
    riff,toBilin'_apply']

private lemma coeff (z w : ℂ) :
    (z+w)/2 + (z-w)/(2 * Complex.I) * Complex.I = z := by
  field_simp
  ring

theorem row_action (a : PositivePairing h B) (s : SDel) :
    b.row h * (h.rep s).val = (s.1 : ℂ) • b.row h := by
  rw [row,Matrix.mul_assoc,← b.hodge a,symH_val (b.siegel a),← Matrix.mul_assoc,hMatrix,
    Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_one,(b.siegel a).W_C,
    smul_smul,← add_smul,coeff,Matrix.smul_mul]

theorem fixed {v : n → ℂ} (a : PositivePairing h B) (e : b.row h *ᵥ v = 0)
    (t : ℂˣ) : (h.rep (t,1)).val *ᵥ v = v := by
  have inj : Function.Injective b.right.mulVec := by
    intro x y he
    have p := congrArg b.left.mulVec he
    simpa only [mulVec_mulVec,b.left_right,one_mulVec] using p
  rw [row,← mulVec_mulVec] at e
  apply inj
  rw [mulVec_mulVec,← b.hodge a,symH_val (b.siegel a),← mulVec_mulVec,
    hMatrix,add_mulVec,smul_mulVec,smul_mulVec,one_mulVec,(b.siegel a).W_mulVec_eq_zero.mp e,
    smul_smul,← add_smul]
  have q : ((t:ℂ)+1)/2 + ((t:ℂ)-1)/(2*Complex.I) * (-Complex.I) = 1 := by
    field_simp; ring
  simp only [Units.val_one,q,one_smul]

set_option maxHeartbeats 480000 in
theorem align_zero {g : gl n} (a : PositivePairing h B) (c : PositivePairing k B)
    (e : Align g h k) {v : n → ℂ} (hv : b.row h *ᵥ v = 0) :
    b.row k *ᵥ ((gl n).mat g *ᵥ v) = 0 := by
  obtain ⟨q,hq⟩ := (Hodge.align_iff g h k).mp e
  have cont : Continuous (fun u : gl n => b.row k *ᵥ (u.val.val *ᵥ v)) := by
    have c : Continuous (fun u : gl n => (u.val.val : Matrix n n ℂ)) :=
      Units.continuous_val.comp continuous_subtype_val
    exact continuous_const.matrix_mulVec (c.matrix_mulVec continuous_const)
  refine drip_cancel ((cont.tendsto q).comp hq) ?_
  intro t
  rw [Function.comp_apply,← map_inv]
  change (t:ℂ) • (b.row k *ᵥ (((k.rep (t,1)⁻¹).val * g.val.val *
    (h.rep (t,1)).val) *ᵥ v)) = _
  rw [← mulVec_mulVec,b.fixed a hv,← mulVec_mulVec,
    mulVec_mulVec _ (b.row k) _,b.row_action c,smul_mulVec,smul_smul]
  simp [t.ne_zero]; rfl

end DarbouxChart
#print axioms DarbouxChart.riff_eq
#print axioms DarbouxChart.align_zero
end JSP1045.PinkBridge

/-! Holomorphicity of the Siegel period maps, through local complex frames. -/
noncomputable section
namespace JSP1045.PinkBridge
open OAI.AlgebraicGeometry.ZilberPink Pink Pink.PointedDomain
open OAI.NumberTheory.Transcendence Groups Matrix QGrp Hodge Analytic
open Exponential.Siegel Filter Set Topology PeriodRelations.ZetaDeterminant
open scoped Plot OAI.NumberTheory.Transcendence.PeriodRelations.ZetaDeterminant
attribute [local instance 100] LieRing.ofAssociativeRing

private lemma from_kernel {r : ℕ} {τ : Mat r} {L : Matrix (Fin r) (Idx r) ℂ}
    (a : ∀ v, W τ *ᵥ v = 0 → L *ᵥ v = 0) :
    L.toCols₂ * τ = L.toCols₁ := by
  have e (v : Fin r → ℂ) : (L.toCols₂ * τ) *ᵥ v = L.toCols₁ *ᵥ v := by
    have k := a (Sum.elim v (-(τ *ᵥ v))) (by simp [W_mulVec])
    rw [← fromCols_toCols L,fromCols_mulVec] at k
    change L.toCols₁ *ᵥ v + L.toCols₂ *ᵥ (-(τ *ᵥ v)) = 0 at k
    rw [mulVec_neg,mulVec_mulVec,← sub_eq_add_neg,sub_eq_zero] at k
    exact k.symm
  apply Matrix.ext_of_mulVec_single
  exact fun _ => e _

namespace DarbouxChart
variable {m : PointedDomain} {p : Middle m} {A : PolarFamily p}
    {i} (b : DarbouxChart (A.form i))

abbrev tau (x : m.dom) := b.period ((m.h x).map p.rep)

lemma aligned_tau {x y : m.dom} {g} (a : Align g (m.h x) (m.h y)) :
    let L := b.row ((m.h x).map p.rep) * (p.rep.rep g⁻¹).val * b.left
    L.toCols₂ * b.tau y = L.toCols₁ := by
  apply from_kernel
  intro v hv
  rw [← mulVec_mulVec,← mulVec_mulVec]
  apply b.align_zero (A.pos i y) (A.pos i x) (a.inv.map p.rep)
  rw [row,← mulVec_mulVec,mulVec_mulVec v,b.right_left,one_mulVec]
  exact hv

theorem hol_tau (x : m.dom) : HolAt b.tau x := by
  obtain ⟨g,e,h,fil⟩ := flag_chart x
  let L (y : m.dom) := b.row ((m.h x).map p.rep) * (p.rep.rep (g y)⁻¹).val * b.left
  have l : HolAt L x := regAt_matrix_mul (regAt_matrix_mul regAt_const
    (QGrp.regAt_mat.mp ((p.rep.hol _).comp (QGrp.regAt_inv h)))) regAt_const
  have c : HolAt (fun y => (L y).toCols₂) x :=
    regAt_matrix.mpr fun j k => regAt_matrix.mp l j (.inr k)
  have d : HolAt (fun y => (L y).toCols₁) x :=
    regAt_matrix.mpr fun j k => regAt_matrix.mp l j (.inl k)
  have unit : IsUnit (L x).toCols₂ := by
    dsimp only [L]
    rw [e,inv_one,map_one,Units.val_one,Matrix.mul_one,row,Matrix.mul_assoc,
      b.right_left,Matrix.mul_one,Exponential.Siegel.W,toCols₂_fromCols]
    exact isUnit_one
  apply (regAt_matrix_mul (regAt_matrix_inv c unit) d).congr
  have t := (regAt_matrix_det c).continuousAt.eventually_ne
    ((isUnit_iff_isUnit_det _).mp unit).ne_zero
  filter_upwards [fil,t] with y hy ty
  have eq : (L y).toCols₂ * b.tau y = (L y).toCols₁ := b.aligned_tau hy
  rw [← eq,← Matrix.mul_assoc,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ty),Matrix.one_mul]

end DarbouxChart
#print axioms DarbouxChart.hol_tau
end JSP1045.PinkBridge

/-! Reading Euler coordinates from a holomorphic flag frame. -/
noncomputable section
namespace JSP1045.PinkBridge
open OAI.AlgebraicGeometry.ZilberPink Pink Pink.PointedDomain
open OAI.NumberTheory.Transcendence Groups Matrix QGrp Hodge Analytic
open Exponential.Siegel Filter Set Topology PeriodRelations.ZetaDeterminant
open scoped Plot OAI.NumberTheory.Transcendence.PeriodRelations.ZetaDeterminant
open scoped RealApproximation Matrix.Norms.Operator
attribute [local instance 100] LieRing.ofAssociativeRing

namespace PolarOrigin
variable {m : PointedDomain} (O : PolarOrigin m) {p : Middle m}

def mobile (x : m.dom) (g : m.P) := m.P.ad g (O.T x) - O.θ

theorem mobile_reg (x) : VRegular (O.mobile x) :=
  (coeffRegular_adjointRep.orbit _).sub vRegular_const

theorem mobile_w (x g) : O.mobile x g ∈ m.P.unipRad.skin := by
  have h := add_mem ((m.P.rind_drop.normal.ad_skin g _).mpr (O.gap x)) (O.Δ_mem g)
  simpa only [mobile,map_sub,Δ,sub_add_sub_cancel] using h

private lemma residue {x y : m.dom} {g} (a : Align g (m.h x) (m.h y)) :
    ∃ V : m.P.lie, Tendsto (fun t : ℂˣ => m.P.ad ((m.h y (t,1))⁻¹)
      (O.mobile x g - O.t y)) drip (𝓝 V) := by
  obtain ⟨q,hq⟩ := (Hodge.align_iff g (m.h x) (m.h y)).mp a
  have u : Continuous (fun z : m.P => m.P.ad z (O.T x)) := by
    apply continuous_induced_rng.mpr
    change Continuous (fun z : m.P => (m.P.ad z (O.T x)).val)
    simp only [QGrp.ad_val]
    have hm : Continuous m.P.mat := Units.continuous_val.comp continuous_subtype_val
    exact (hm.mul continuous_const).mul (hm.comp continuous_inv)
  refine ⟨_,(((u.tendsto q).comp hq).sub (tendsto_const_nhds (x := O.T y))).congr ?_⟩
  intro t
  rw [Function.comp_apply,mobile,PolarOrigin.t,sub_sub_sub_cancel_right,
    map_mul,Module.End.mul_apply,O.fixed,map_mul,Module.End.mul_apply,map_sub,
    ← map_inv,O.fixed]

theorem mobile_depth {x y : m.dom} {g} (a : Align g (m.h x) (m.h y)) :
    depth (O.T y) (O.mobile x g - O.t y) = 0 := by
  obtain ⟨V,t⟩ := O.residue a
  have v : (m.h y).WeightReality m.D.stain := m.D.varnish y.val
  have hd : depth (O.T y) (O.mobile x g - O.t y) ∈ m.D.stain.skin := (O.atPoint y).dmem (sub_mem (O.mobile_w x g) (O.gap y))
  refine drip_cancel (((depth (O.T y)).continuous_of_finiteDimensional.tendsto V).comp t) ?_
  intro u
  rw [Function.comp_apply,← map_inv,depth_ad _ (O.fixed y _),
    v.ad_u _ hd,smul_smul]
  simp [u.ne_zero]

variable {A : PolarFamily p} {i} (b : DarbouxChart (A.form i))

theorem mobile_row {x y : m.dom} {g} (a : Align g (m.h x) (m.h y)) :
    b.row ((m.h y).map p.rep) *ᵥ (p.π (O.mobile x g) - O.middle p y) = 0 := by
  obtain ⟨V,t⟩ := O.residue a
  let L := b.row ((m.h y).map p.rep)
  have c : Continuous (fun X : m.P.lie => L *ᵥ p.π X) :=
    continuous_const.matrix_mulVec p.π.continuous_of_finiteDimensional
  rw [middle,← map_sub]
  refine drip_cancel ((c.tendsto V).comp t) ?_
  intro u
  rw [Function.comp_apply,p.π_ad _ (sub_mem (O.mobile_w x g) (O.gap y)),stdOp_eq,← map_inv]
  change (u:ℂ) • (b.row ((m.h y).map p.rep) *ᵥ
    (((m.h y).map p.rep).rep (u,1)⁻¹).val.mulVec _) = _
  rw [mulVec_mulVec,b.row_action (A.pos i y),smul_mulVec,smul_smul]
  simp [u.ne_zero]

end PolarOrigin
#print axioms PolarOrigin.mobile_row
#print axioms PolarOrigin.mobile_depth
end JSP1045.PinkBridge

/-! Holomorphic Heisenberg coordinates for every connected mixed domain. -/
noncomputable section
namespace JSP1045.PinkBridge
open OAI.AlgebraicGeometry.ZilberPink Pink Pink.PointedDomain
open OAI.NumberTheory.Transcendence Groups Matrix QGrp Hodge Analytic
open Exponential.Siegel Filter Set Topology PeriodRelations.ZetaDeterminant
open scoped Plot OAI.NumberTheory.Transcendence.PeriodRelations.ZetaDeterminant
attribute [local instance 100] LieRing.ofAssociativeRing

lemma quad_on_kernel {r : ℕ} {τ : Mat r} (h : IsSiegel τ)
    {w v : Vect r} (hv : W τ *ᵥ v = 0) :
    thetaQuad τ (w + v) = thetaQuad τ w + w ⬝ᵥ J (Fin r) ℂ *ᵥ v := by
  have sym := quad_transpose τ (fstV w) (fstV v)
  rw [h.1.eq] at sym
  rw [thetaQuad,mulVec_add,hv,add_zero,fstV_add,add_dotProduct,thetaQuad,
    pair_blocks,W_mulVec,dotProduct_add (fstV v),← sym,dotProduct_comm (fstV v)]
  rw [W_mulVec,add_comm,← eq_neg_iff_add_eq_zero] at hv
  rw [hv,dotProduct_neg,sub_neg_eq_add,add_comm _ (sndV w ⬝ᵥ fstV v)]

namespace PolarOrigin
variable {m : PointedDomain} (O : PolarOrigin m) {p : Middle m} {A : PolarFamily p}
    {i} (b : DarbouxChart (A.form i))

def w (x : m.dom) := b.right *ᵥ O.middle p x

def z (x : m.dom) := W (b.tau x) *ᵥ O.w b x

def frame (x : m.dom) (g : m.P) := b.right *ᵥ p.π (O.mobile x g)

lemma reg_frame (x : m.dom) : Regular (O.frame b x) := by
  have r : Regular (fun g => p.π (O.mobile x g)) :=
    regular_pi_iff.mpr fun k => O.mobile_reg x ((LinearMap.proj k).comp p.π)
  exact regular_const.matrix_mulVec r

lemma frame_zero {x y : m.dom} {g} (a : Align g (m.h x) (m.h y)) :
    W (b.tau y) *ᵥ (O.frame b x g - O.w b y) = 0 := by
  rw [frame,w,← mulVec_sub,mulVec_mulVec]
  exact O.mobile_row b a

lemma frame_z {x y : m.dom} {g} (a : Align g (m.h x) (m.h y)) :
    W (b.tau y) *ᵥ O.frame b x g = O.z b y := by
  rw [z,← sub_eq_zero,← mulVec_sub]
  exact O.frame_zero b a

lemma frame_quad {x y : m.dom} {g} (a : Align g (m.h x) (m.h y)) :
    thetaQuad (b.tau y) (O.frame b x g) = thetaQuad (b.tau y) (O.w b y) -
      riff (A.form i) (O.middle p y) (p.π (O.mobile x g) - O.middle p y) := by
  have f := quad_on_kernel (b.siegel (A.pos i y)) (w := O.w b y) (O.frame_zero b a)
  rw [add_sub_cancel] at f
  rw [f,b.riff_eq,sub_neg_eq_add,mulVec_sub b.right]
  rfl

theorem hol_z (x : m.dom) : HolAt (O.z b) x := by
  obtain ⟨g,e,h,fil⟩ := flag_chart x
  have hp := b.hol_tau x
  have hW : HolAt (fun t => W (b.tau t)) x := by
    refine regAt_matrix.mpr fun i j => ?_
    cases j with
    | inl j => exact regAt_matrix.mp hp i j
    | inr j => exact regAt_const
  have hr : HolAt (fun y => O.frame b x (g y)) x :=
    (Plot.regAt (O.reg_frame b x) _).comp h
  exact (hW.lit_mulVec hr).congr (fil.mono fun _ a => O.frame_z b a)

private lemma quad_reg {x : m.dom} {g : m.dom → m.P} (h : HolAt g x) :
    HolAt (fun y => fstV (O.frame b x (g y)) ⬝ᵥ O.z b y) x := by
  have hr : HolAt (fun y => O.frame b x (g y)) x :=
    (Plot.regAt (O.reg_frame b x) _).comp h
  exact RegAt.sum fun k _ => (hr.apply (.inl k)).mul ((O.hol_z b x).apply k)

variable (D : ∀ i, DarbouxChart (A.form i))

def corrected (j k : m.P.n) (x : m.dom) :=
  O.center x j k + thetaQuad ((D (some (j,k))).tau x) (O.w (D (some (j,k))) x)
    - thetaQuad ((D none).tau x) (O.w (D none) x)

theorem hol_corrected (j k : m.P.n) (x : m.dom) : HolAt (O.corrected D j k) x := by
  obtain ⟨g,e,h,fil⟩ := flag_chart x
  have hc : HolAt (fun y => (depth O.θ (O.mobile x (g y))).val j k) x :=
    (Plot.regAt (O.mobile_reg x ((m.P.cell j k).comp (depth O.θ))) _).comp h
  apply ((hc.add (O.quad_reg (D (some (j,k))) h)).sub (O.quad_reg (D none) h)).congr
  filter_upwards [fil] with y hy
  have f (s) : fstV (O.frame (D s) x (g y)) ⬝ᵥ O.z (D s) y =
      thetaQuad ((D s).tau y) (O.w (D s) y) -
        riff (A.form s) (O.middle p y) (p.π (O.mobile x (g y)) - O.middle p y) := by
    rw [← O.frame_z (D s) hy]
    exact O.frame_quad (D s) hy
  have d := (O.atPoint y).play p j k _ (O.mobile_w x (g y))
  change (depth O.θ (O.mobile x (g y))).val j k - O.center y j k -
    riff (p.scroll j k) (O.middle p y) (p.π (O.mobile x (g y)) - O.middle p y) =
    m.P.cell j k (depth (O.T y) (O.mobile x (g y) - O.t y)) at d
  rw [O.mobile_depth hy,map_zero,← A.difference,riff_sub] at d
  rw [f,f,corrected]
  linear_combination d

end PolarOrigin
#print axioms PolarOrigin.hol_corrected
#print axioms PolarOrigin.hol_z
end JSP1045.PinkBridge
