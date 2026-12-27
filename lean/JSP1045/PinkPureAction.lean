/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math (OpenAI and contributors).
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Pink/
PureAction.lean, ArithmeticStabilizer.lean, OrthogonalGauge.lean.
Use the elementary component bound from PinkRealFinite, and keep only
the domain-level facts needed to construct the peak forms.
-/
import JSP1045.PinkRealFinite
import OAI.NumberTheory.Transcendence.Groups.Affine.Euclidean
import OAI.AlgebraicGeometry.ZilberPink.Pink.PurePolarization
import OAI.AlgebraicGeometry.ZilberPink.Pink.TransporterBounds
import OAI.AlgebraicGeometry.ZilberPink.Pink.EllipticNeighborhood
import OAI.AlgebraicGeometry.ZilberPink.Pink.IntegralNeat
import OAI.NumberTheory.Transcendence.Groups.Arith.Levels
import Mathlib.Analysis.Matrix.Order

noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set Filter Topology

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped Matrix.Norms.Operator

private lemma warmer (G : QGrp) {x} (h : x ∈ warm (G.pts ℝ)) :
    x ∈ closure {y | y ∈ G.pts ℚ ∧ y ∈ warm (G.pts ℝ)} := by
  let u : G.pts ℝ := ⟨x,warm_le _ h⟩
  obtain ⟨V,o,e⟩ := G.steam_clear.open_comp
  have xv : x ∈ V := show u ∈ Subtype.val ⁻¹' V by rw [e]; exact (mem_warm _ u).mp h
  rw [mem_closure_iff_frequently]
  refine ((mem_closure_iff_frequently.mp (G.mist_warm h)).and_eventually
    (o.eventually_mem xv)).mono (fun y ⟨r,v⟩ => ⟨r,(mem_warm _ ⟨y,G.rat_real r⟩).mpr ?_⟩)
  rw [← e]; exact v

namespace PointedDomain
variable {m : PointedDomain}

lemma peak_moves_compact (C : ℝ) :
    IsCompact {g : m.moves | ‖m.movesMat g‖ ≤ C ∧ ‖m.movesMat (g⁻¹)‖ ≤ C} := by
  have k := (isCompact_closedBall (0 : m.P.Mat) C).prod (isCompact_closedBall (0 : m.P.Matᵐᵒᵖ) C)
  have e := Units.isClosedEmbedding_embedProduct.comp
    (m.P.closedEmbedding_std.comp m.closed_moves.isClosedEmbedding_subtypeVal)
  simpa only [Set.preimage,Set.mem_prod,Metric.mem_closedBall,dist_zero_right]
    using! e.isCompact_preimage k

lemma peak_toric_stable (g) (h : g ∈ m.rats) :
    MapsTo (fun x => g • x) m.toric m.toric :=
  fun x => ((m.h x).toric_iff_conj _ h (h_act g.property x)).mp

namespace Prime
variable (p : m.Prime)
include p

lemma peak_warm : warm m.moves = Pink.warm (m.P.pts ℝ) := by rw [m.warm_eq,actionGroup,p.real]

lemma peak_warm_le : Pink.warm (m.P.pts ℝ) ≤ m.moves := by rw [← p.peak_warm]; exact Pink.warm_le _

lemma peak_powers (g : m.moves) : ∃ k : ℕ, 0 < k ∧ g ^ k ∈ connectedComponent 1 := by
  have v : VLe m.moves (Pink.warm m.moves) := by
    rw [p.peak_warm]
    exact (VLe.of_le p.moves_real).trans (JSP1045.PinkBridge.real_few m.P)
  obtain ⟨k,n,-,h⟩ := Subgroup.exists_pow_mem_of_index_ne_zero v g
  exact ⟨k,n,(mem_warm _ _).mp h⟩

lemma peak_dense : connectedComponent (1 : m.moves) ⊆ closure (m.rats : Set m.moves) := by
  intro g hg
  rw [closure_subtype]
  refine closure_mono ?_
    (warmer m.P (by rw [← p.peak_warm]; exact (mem_warm _ g).mpr hg))
  exact fun y ⟨r,w⟩ => ⟨⟨y,p.peak_warm_le w⟩,r,rfl⟩

lemma peak_span_moves :
    Submodule.span ℂ (m.movesMat '' connectedComponent 1) = ⊤ := by
  refine top_unique (p.span.ge.trans (Submodule.span_le.mpr ?_))
  rintro _ ⟨g,rfl⟩
  have h : VRegular m.P.mat := vRegular_matrix.mpr (regular_subtype_val.units_val)
  have hg : g ∈ zClosure (Subtype.val '' connectedComponent (1 : m.moves)) := by rw [m.zdense]; trivial
  refine zClosure_minimal ?_ (h.zClosed_mem (Submodule.span ℂ (m.movesMat '' connectedComponent 1))) hg
  rintro _ ⟨g,hg,rfl⟩; exact Submodule.subset_span ⟨g,hg,rfl⟩

lemma peak_fixed (g : m.moves) (x : m.dom) (c : ∀ t, Commute g.val (m.h x t)) :
    g • x = x :=
  Subtype.ext (p.inj (Hodge.ext_fun fun t => (h_act g.property x t).trans
    (by rw [(c t).eq,mul_inv_cancel_right])))

lemma peak_elliptic :
    ∃ h : m.rats, ∀ᶠ g : m.rats in 𝓝 h, ∃ x ∈ m.toric, g.val • x = x := by
  obtain ⟨a,r,h⟩ := (p.seed m.pt).silver.elliptic
  let b : m.rats := ⟨⟨a,p.peak_warm_le (h.self_of_nhds r).1⟩,r⟩
  refine ⟨b,?_⟩
  have t : Tendsto (fun g : m.rats => g.val.val) (𝓝 b) (𝓝 a) :=
    (continuous_subtype_val.comp continuous_subtype_val).tendsto b
  filter_upwards [t.eventually h] with g hg
  obtain ⟨-,tor,y,w,c⟩ := hg g.property
  have u (s) : Commute g.val.val (m.h (m.act y m.pt) s) := by rw [h_act (p.peak_warm_le w)]; exact c s
  exact ⟨_, Hodge.toric_of_inside (T := QGrp.denQ (x := g.val.val) g.property) tor
    (fun s => (QGrp.denQ_mem ..).mpr (u s)), p.peak_fixed _ _ u⟩

set_option maxHeartbeats 800000 in
open DirectSum in
lemma peak_centralizer (x) (hx : x ∈ m.toric) (b : m.P.Mat)
    (h : ∀ g ∈ m.rats, g • x = x → Commute (m.movesMat g) b) :
    ∀ n v, v ∈ m.flag x n → b *ᵥ v ∈ m.flag x n := by
  let T := (m.h x).mumfordTate
  have tor : T.group.Tor := hx
  have reg : Regular T.group.mat := regular_subtype_val.units_val
  have z : ZClosed {y | Commute (T.group.mat y) b} :=
    (reg.mul regular_const).zClosed_eq (regular_const.mul reg)
  have zw : SetLike.coe (Pink.warm (T.group.pts ℝ)) ⊆ _ := fun y w =>
    closure_minimal (by
      rintro u ⟨r,k⟩
      have ww := p.peak_warm_le (warm_map T.inc.hom T.inc.continuous
        (fun _ => T.inc.mem_pts) k)
      refine h ⟨_,ww⟩ (T.inc.mem_pts r) (p.peak_fixed _ _ fun s => ?_)
      have c : Commute u ((m.h x).localize s) := tor.diagonalizable.commute ..
      exact c.map T.inc.hom)
      z.isClosed_euclidean (warmer _ w)
  have l := zClosure_minimal zw z
  rw [T.group.steam_clear.heated.dense (m.h x).conn_pigment T.group.span_clear] at l
  intro n v hv
  rw [flag,(m.h x).F_eq] at hv ⊢
  refine map_part_le ((m.h x).hue.map_piece _ b.mulVecLin ?_) _ ⟨v,hv,rfl⟩
  intro s a
  have e : Commute (m.P.mat (m.h x s)) b := l (mem_univ ((m.h x).localize s))
  rw [Hodge.hue_act,Hodge.hue_act,mulVecLin_apply,mulVecLin_apply,mulVec_mulVec,mulVec_mulVec,e.eq]

end Prime

lemma peak_virtually_moves (m : PointedDomain) : VLe (m.P.pts ℚ) m.moves :=
  ((JSP1045.PinkBridge.real_few m.P).trans_le' m.P.rat_real).trans_le ((warm_mono le_sup_left).trans m.warm_moves)

theorem peak_arithmetic (m : PointedDomain) (K : m.Level) : Arithmetic (m.Gamma K) := by
  have c := (DefinedOver.IsLevel.arithmetic K.property 1).commensurable
  refine ⟨m.Gamma_rat K, ?_⟩
  rw [Gamma_levelAt]
  exact VLe.commensurable (c.vle.trans_le' inf_le_right)
    ((m.peak_virtually_moves.trans_le' (subpoints_int_le _)).inf c.vle')

def peakMirror (x : m.dom) : m.moves :=
  ⟨_,m.warm_moves ((m.D.varnish x.val).warm_mem _ iDel_cc)⟩

lemma peakMirror_smul (g : m.moves) (x : m.dom) :
    peakMirror (g • x) = g * peakMirror x * g⁻¹ :=
  Subtype.ext (h_act g.property x _)

lemma continuous_peakMirror : Continuous (peakMirror (m := m)) :=
  ((m.D.continuous_h _).comp continuous_subtype_val).subtype_mk _

abbrev peakModel (O : GL m.P.n ℂ) : m.moves →* GL m.P.n ℂ :=
  ((MulAut.conj O).toMonoidHom.comp m.P.std).comp m.moves.subtype

/-- The coordinates transform O, from the original ones to orthonormal ones. -/
structure PeakGaugeChoice (x : m.dom) where
  prime : m.Prime
  O : GL m.P.n ℂ
  ad (g : m.moves) : star (peakModel O g) = peakModel O (peakMirror x * g⁻¹ * peakMirror x)

namespace Prime
variable (p : m.Prime)
include p

lemma peak_sq (x : m.dom) : peakMirror x * peakMirror x = 1 := Subtype.ext (p.J_sq x)

lemma peak_fix (x : m.dom) : peakMirror x • x = x :=
  p.peak_fixed _ _ (fun _ => (Commute.all _ _).map (m.h x).hom)

open scoped MatrixOrder ComplexOrder in
lemma peak_optic (x : m.dom) : Nonempty (PeakGaugeChoice x) := by
  obtain ⟨l⟩ := p.lens
  obtain ⟨o,u,e⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp
    (l.pos x).isStrictlyPositive
  let O := u.unit
  let B := l.isUnit.unit
  let J := (peakMirror x).val.val
  have sq : J * J = 1 := congrArg (fun g : m.moves => g.val.val) (p.peak_sq x)
  have gram : star O * O = B * J := Units.ext e.symm
  refine ⟨⟨p,O,fun g => ?_⟩⟩
  let G := g.val.val
  have pair : star G * B = B * G⁻¹ := by
    refine eq_mul_inv_iff_mul_eq.mpr (Units.ext ?_)
    change (m.P.mat g.val)ᴴ * _ * _ = _
    rw [p.herm]
    exact l.paired g.val
  change star (O * G * O⁻¹) = O * (J * G⁻¹ * J) * O⁻¹
  rw [star_mul,star_mul,star_inv,inv_mul_eq_iff_eq_mul, ← mul_assoc (star O),
    eq_mul_inv_iff_mul_eq, mul_assoc,← mul_assoc (star O),gram,← mul_assoc, pair]
  simp only [← mul_assoc]
  rw [mul_assoc B J,sq,mul_one]

end Prime
namespace PeakGaugeChoice
variable {x : m.dom} (s : PeakGaugeChoice x)

abbrev f := peakModel s.O

lemma inj : Function.Injective s.f :=
  (MulAut.conj s.O).injective.comp (Subtype.val_injective.comp Subtype.val_injective)

lemma continuous : Continuous s.f :=
  (continuous_const.mul (continuous_subtype_val.comp continuous_subtype_val)).mul continuous_const

lemma unit {g} (h : g • x = x) : star (s.f g) = (s.f g)⁻¹ := by
  rw [s.ad, ← map_inv]
  have t := peakMirror_smul g x
  rw [h] at t
  congr 1
  nth_rw 2 [t]
  rw [← mul_assoc,← mul_assoc,inv_mul_cancel_right,s.prime.peak_sq,one_mul]

end PeakGaugeChoice
end PointedDomain
end OAI.AlgebraicGeometry.ZilberPink.Pink
#print axioms OAI.AlgebraicGeometry.ZilberPink.Pink.PointedDomain.Prime.peak_optic
#print axioms OAI.AlgebraicGeometry.ZilberPink.Pink.PointedDomain.peak_arithmetic
