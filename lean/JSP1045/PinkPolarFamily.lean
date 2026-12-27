/-
SPDX-License-Identifier: Apache-2.0
The openness argument and the congruence of positive forms adapt
ShearCalibration.diff and PointedDomain.Prime.lens from OpenAI/math,
commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
OAI/AlgebraicGeometry/ZilberPink/Pink/{RationalPairing,PurePolarization}.lean.
-/
import JSP1045.PinkPolarMotion
import OAI.AlgebraicGeometry.ZilberPink.Pink.PolarRich

/-! Simultaneous rational polarizations over the entire connected domain. -/
noncomputable section
namespace JSP1045.PinkBridge
open OAI.AlgebraicGeometry.ZilberPink Pink Pink.PointedDomain
open OAI.NumberTheory.Transcendence Groups Matrix QGrp Hodge PositiveForms Filter Topology
attribute [local instance 100] LieRing.ofAssociativeRing
open scoped ComplexOrder

variable {m : PointedDomain}

/-- A single scaling works for an arbitrary finite family of bracket forms. -/
private lemma positive_shift {n : Type} [Fintype n] [DecidableEq n] {h : Hodge (gl n)}
    {ψ β : Matrix n n ℂ} (a : PositivePairing h ψ) (b : ShearCalibration h.J β) :
    ∀ᶠ k : ℕ in atTop, PositivePairing h ((k : ℂ) • ψ + β) := by
  let J := h.J
  have lim : Tendsto (fun k : ℕ => -(ψ*J) + (k:ℝ)⁻¹ • (-(β*J))) atTop (𝓝 (-(ψ*J))) := by
    simpa using (tendsto_const_nhds (x := -(ψ*J))).add
      ((tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop.smul_const (-(β*J)))
  filter_upwards [lim.eventually (open_pos a.pos),eventually_gt_atTop 0] with k t hk
  have pr : 0 < (k:ℝ) := by positivity
  have r := (t (a.pos.isHermitian.add ((b.herm a.violin.2.1).smul
    (by simp [IsSelfAdjoint])))).smul pr
  rw [smul_add,smul_inv_smul₀ pr.ne',smul_neg] at r
  refine ⟨a.violin,(a.bow.nsmul k).add b,?_⟩
  rw [add_mul,neg_add,smul_mul_assoc]
  simpa only [Nat.cast_smul_eq_nsmul] using r

abbrev Middle (m : PointedDomain) := LieSubquotient m.P.unipRad m.D.stain

variable (p : Middle m)

theorem scroll_paired (i j : m.P.n) {g} (hg : g ∈ polarMoves m) :
    Paired (p.scroll i j) (p.rep.rep g).val := by
  have t := (m.D.stock m.pt.val).varnish
  apply Matrix.toBilin'.injective
  rw [← Matrix.toBilin'_comp]
  refine LinearMap.BilinForm.ext fun x y => ?_
  obtain ⟨X,hx,rfl⟩ := p.surj x
  obtain ⟨Y,hy,rfl⟩ := p.surj y
  have f (Z) (hz : Z ∈ m.P.unipRad.skin) :
      Matrix.toLin' (p.rep.rep g).val (p.π Z) = p.π (m.P.ad g Z) := by
    rw [p.π_ad _ hz,stdOp_eq]; rfl
  rw [LinearMap.BilinForm.comp_apply,f X hx,f Y hy,p.scroll_π i j t hx hy,
    p.scroll_π i j t ((p.normal.ad_skin ..).mpr hx) ((p.normal.ad_skin ..).mpr hy),
    ← ad_bracket,hg.2.2 _ (t.bracket_w hx hy)]

theorem positive_on_domain {B : Matrix p.n p.n ℂ}
    (pos : PositivePairing ((m.h m.pt).map p.rep) B)
    (inv : ∀ g ∈ polarMoves m, Paired B (p.rep.rep g).val) (x : m.dom) :
    PositivePairing ((m.h x).map p.rep) B := by
  have v := (m.D.stock x.val).varnish
  obtain ⟨_,a⟩ := p.audible (m.D.stock x.val)
  obtain ⟨g,hg,hx⟩ := polar_transitive m x m.pt
  have eq : ((m.h m.pt).map p.rep).J * (p.rep.rep g).val =
      (p.rep.rep g).val * ((m.h x).map p.rep).J := by
    change (p.rep.rep (m.h m.pt iDel)).val * _ = _ * (p.rep.rep (m.h x iDel)).val
    rw [← hx,h_act hg.1,← Units.val_mul,← map_mul,inv_mul_cancel_right,map_mul,Units.val_mul]
  have pair : Paired B ((m.h x).map p.rep).J := by
    have a := ((inv _ (inv_mem hg)).mul pos.bow.paired).mul (inv g hg)
    change Paired B ((p.rep.rep g⁻¹).val * (p.rep.rep (m.h m.pt iDel)).val * (p.rep.rep g).val) at a
    rw [← hx,h_act hg.1,← Units.val_mul,← Units.val_mul,← map_mul,← map_mul] at a
    simpa only [mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one] using! a
  refine ⟨a.violin,⟨pos.bow.rat,pos.bow.skew,pair⟩,?_⟩
  have ker := v.drop.le.trans ((RadLayer.mid.slab v).kernel p v)
  have real := QGrp.Hom.real_of_plus ker (m.moves_le hg.1)
  have herm : (p.rep.rep g).valᴴ = (p.rep.rep g).valᵀ :=
    herm_real (congrArg (gl p.n).mat ((gl p.n).real_iff.mp real))
  have e := pos.pos.conjTranspose_mul_mul_same (B := (p.rep.rep g).val)
    (mulVec_injective_iff_isUnit.mpr (p.rep.rep g).isUnit)
  rw [herm,mul_neg,neg_mul,mul_assoc,mul_assoc,eq,← mul_assoc B,← mul_assoc,
    ← mul_assoc,inv g hg] at e
  exact e

/-- The positive forms are indexed by the matrix cells of the original
datum. Subtracting their common reference recovers each bracket coordinate. -/
structure PolarFamily (p : Middle m) where
  ref : Matrix p.n p.n ℂ
  positive (x : m.dom) : PositivePairing ((m.h x).map p.rep) ref
  shifted (i j : m.P.n) (x : m.dom) :
    PositivePairing ((m.h x).map p.rep) (ref + p.scroll i j)
  invariant (g) : g ∈ m.P.charter.inside → Paired ref (p.rep.rep g).val

theorem polar_family : Nonempty (PolarFamily p) := by
  have stock := m.D.stock m.pt.val
  obtain ⟨B,b,t⟩ := stock.polar (.rad .mid) p
  have a : PositivePairing ((m.h m.pt).map p.rep) (-B) :=
    AbelianType.audible ⟨(RadLayer.mid.slab stock.varnish).bright p stock.varnish,
      b.felt.cog,p.violin_formula stock.varnish⟩ b.felt
  obtain ⟨k,hk,pk⟩ := ((eventually_all.mpr fun i => eventually_all.mpr fun j =>
    positive_shift a (p.scroll_bow i j stock.varnish)).and (eventually_gt_atTop 0)).exists
  let P := (k : ℂ) • (-B)
  have pr : 0 < (k : ℝ) := by positivity
  have pp : PositivePairing ((m.h m.pt).map p.rep) P := by
    refine ⟨a.violin,a.bow.nsmul k,?_⟩
    unfold P
    rw [smul_mul_assoc,← smul_neg]
    simpa only [Nat.cast_smul_eq_nsmul] using a.pos.smul pr
  have pinv (g) (hg : g ∈ m.P.charter.inside) : Paired P (p.rep.rep g).val := by
    unfold P
    rw [Paired,mul_smul_comm,smul_mul_assoc,mul_neg,neg_mul,t g hg]
  refine ⟨⟨P,positive_on_domain p pp (fun g hg => pinv g hg.2.1),?_,pinv⟩⟩
  intro i j
  refine positive_on_domain p (hk i j) (fun g hg => ?_)
  rw [Paired,mul_add,add_mul]
  exact congrArg₂ (· + ·) (pinv g hg.2.1) (scroll_paired p i j hg)

#print axioms polar_family
end JSP1045.PinkBridge
