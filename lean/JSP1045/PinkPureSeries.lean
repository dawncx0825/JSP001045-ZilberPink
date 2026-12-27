/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math (OpenAI and contributors).
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Pink/
PureDomainLaws.lean, PeakGauge.lean, PureDomainProof.lean.
The analytic stage uses the actual domain action and charts. Neither
an algebraic quotient nor a System or DomainLaws instance is needed.
-/
import JSP1045.PinkPurePolar
import JSP1045.PinkNeatFree
import OAI.AlgebraicGeometry.ZilberPink.Pink.ComplexCharts
import OAI.AlgebraicGeometry.ZilberPink.Pink.ToricFlags
import OAI.AlgebraicGeometry.ZilberPink.Pink.PluckerLine
import OAI.AlgebraicGeometry.ZilberPink.Pink.PeakGrowth
import OAI.AlgebraicGeometry.ZilberPink.Pink.SeparatingSeries
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Pink
open OAI.NumberTheory.Transcendence Groups Matrix Set OAI.NumberTheory.Transcendence.MumfordTate PurePeriod Filter Topology Analytic

attribute [local instance 100] LieRing.ofAssociativeRing
namespace PointedDomain
variable {m : PointedDomain}
/-- PureDomain from pure seat. -/
abbrev PureDomainData.directStage (l : PureDomainData m) : PureDomain where
  n := m.P.n
  nonempty := l.nonempty
  D := m.dom
  t2 := m.t2
  simply := l.simply
  o := m.pt
  cm := m.toric
  G := m.moves
  H := m.rats
  r := m.movesMat
  B := l.B
  F := m.flag
  cont x := by
    have := m.continuous_act
    exact continuous_id.smul continuous_const
  hol g := m.hol_act g.val
  trans := PointedDomain.transitive
  dense := l.dense
  continuous := Units.continuous_val.comp (continuous_subtype_val.comp continuous_subtype_val)
  compact := l.compact
  r_rat g hg := by
    intro σ hσ
    exact congrArg Units.val (mem_subpoints.mp (show g.val ∈ m.P.pts ℚ from hg) σ hσ)
  powers g _ := l.powers g
  span := l.span
  elliptic := by
    obtain ⟨h,hh⟩ := l.elliptic
    exact ⟨h, hh.mono (by rintro g ⟨x,-,hx⟩; exact ⟨x,hx⟩)⟩
  isom := l.isom
  B_rat := l.rat
  pure_F := l.pure
  eqvt := l.eqvt
  horiz := l.horiz
  fibers w := (finite_singleton w).preimage l.inj.injOn
  cm_ne := by
    obtain ⟨h,hh⟩ := l.elliptic
    obtain ⟨x,hx,-⟩ := hh.self_of_nhds
    exact ⟨x,hx⟩
  cm_stable := l.stable
  cm_centralizer := l.centralizer

end PointedDomain

open OAI.NumberTheory.Transcendence Groups Matrix Set OAI.NumberTheory.Transcendence.MumfordTate PurePeriod Filter Topology NormedSpace OAI.NumberTheory.Transcendence.Exponential.Flow.Bridge

namespace PointedDomain.PeakGaugeChoice
variable {m : PointedDomain} {x : m.dom}

open scoped Matrix.Norms.Operator

lemma rays (s : PeakGaugeChoice x) (y) :
    ∃ u : ℕ → m.moves, u 0 • x = y ∧
      Tendsto u atTop (𝓝 1) ∧
      (∀ n, u (n+1) * u (n+1) = u n) ∧
      (∀ n, turn (peakMirror x) (u n) = u n) := by
  obtain ⟨g,X,c,h,e,z,r⟩ := s.beams
  let a (n : ℕ) := (2⁻¹:ℝ)^n
  refine ⟨(fun n => g (a n,y)),by simp [a,r],?_,?_,?_⟩
  · have t : Tendsto a atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    rw [← z y]
    exact (c.tendsto _).comp (t.prodMk_nhds tendsto_const_nhds)
  · intro n
    apply s.inj
    rw [map_mul,e,e]
    refine Units.ext ((NormedSpace.exp_add_of_commute (Commute.refl (a (n+1) • X y))).symm.trans
      (congrArg exp ?_))
    rw [← add_smul]
    exact congrArg (· • X y) (by unfold a; ring)
  · intro n
    apply s.inj
    rw [turn,← s.ad,e]
    exact Units.ext (IsSelfAdjoint.exp ((IsSelfAdjoint.all _).smul (h y)))

lemma sun (s : PeakGaugeChoice m.pt) (l : m.PureDomainData)
    (L : FlagLine l.directStage) (star : ∀ A, L.R Aᴴ = (L.R A)ᴴ) : Nonempty (PeakCoefficients L) := by
  let T := (WithLp.linearEquiv 2 ℂ (L.m → ℂ)).symm
  let W := T.toLinearMap.comp (L.R s.O.val).mulVecLin
  let P g := L.R (s.f g).val
  have w (g v) : W (travel L g v) = toEuclideanLin (P g) (W v) := by
    rw [toEuclideanLin,toLpLin_apply]
    change T (_ *ᵥ _ *ᵥ _) = T (L.R _ *ᵥ _ *ᵥ _)
    have eq : s.O.val * l.directStage.r g = (s.f g).val * s.O.val :=
      congrArg Units.val (inv_mul_cancel_right (s.O * (show m.moves from g).val.val) s.O).symm
    rw [mulVec_mulVec,mulVec_mulVec,← map_mul,← map_mul,eq]
  have j (g) : P (turn (peakMirror m.pt) g) = (P g)ᴴ :=
    (congrArg (fun z => L.R z.val) (s.ad g).symm).trans (star _)
  have i : Function.Injective W :=
    T.injective.comp (mulVec_injective_of_isUnit (s.O.isUnit.map L.R))
  have pos : 0 < ‖W L.baseGenerator‖ := norm_pos_iff.mpr
    (by rw [← map_zero W]; exact i.ne L.baseGenerator_ne)
  let c := (‖W L.baseGenerator‖ : ℂ)⁻¹
  refine ⟨{
    inj := l.inj
    j := peakMirror m.pt
    sq := s.prime.peak_sq _
    fix := s.prime.peak_fix _
    unit := fun {g} h => s.inj (((s.ad g).symm.trans (s.unit h)).trans (map_inv s.f g).symm)
    rays := s.rays
    W := c • W
    injects := (smul_right_injective _ (show c ≠ 0 from inv_ne_zero (by exact_mod_cast pos.ne'))).comp i
    adj := ?_
    norm := by simp only [LinearMap.smul_apply,c,norm_smul,norm_inv,Complex.norm_real,
      Real.norm_eq_abs,abs_norm,inv_mul_cancel₀ pos.ne']
  }⟩
  intro g v u
  simp only [LinearMap.smul_apply,inner_smul_left,inner_smul_right,w,j,
    toEuclideanLin_conjTranspose_eq_adjoint,LinearMap.adjoint_inner_right,map_smul]

end PointedDomain.PeakGaugeChoice
end OAI.AlgebraicGeometry.ZilberPink.Pink

namespace JSP1045.PinkBridge
open OAI.AlgebraicGeometry.ZilberPink Pink Pink.PointedDomain PurePeriod
open OAI.NumberTheory.Transcendence Groups Matrix Set Analytic
attribute [local instance 100] LieRing.ofAssociativeRing
variable {m : PointedDomain} {K : m.Level}

theorem pure_free (hc : m.IntegralNeat K) {g} (hg : g ∈ m.Gamma K)
    {x} (h : m.act g x = x) : g = 1 := by
  have gm := m.Gamma_moves K hg
  have fix (n : ℕ) : m.act (g ^ n) x = x := by
    induction n with
    | zero => rw [pow_zero,PointedDomain.act_one]
    | succ n ih => rw [pow_succ,PointedDomain.act_mul (pow_mem gm n) gm,h,ih]
  have fin := arith_transport_center m K (isCompact_singleton (x := x))
    (isCompact_singleton (x := x))
  obtain ⟨r,s,hrs,he⟩ := fin.exists_lt_map_eq_of_forall_mem
    (f := fun n : ℕ => ((g ^ n : m.P) : m.P ⧸ Subgroup.center m.P))
    (fun n => by exact ⟨⟨g^n,pow_mem hg n,x,rfl,fix n⟩,rfl⟩)
  have hs : g ^ (s-r) ∈ Subgroup.center m.P := by
    have eq := QuotientGroup.eq.mp he
    rw [show g ^ s = g ^ r * g ^ (s-r) from by rw [← pow_add,Nat.add_sub_of_le hrs.le],
      inv_mul_cancel_left] at eq
    exact eq
  rw [hc.centerless,Subgroup.mem_bot] at hs
  exact Subtype.ext ((hc.neat g hg).mem_of_pow_mem zClosed_subgroup_bot
    (Nat.sub_pos_of_lt hrs) (congrArg Subtype.val hs))

theorem pure_summable (l : m.PureDomainData) (hc : m.IntegralNeat K) :
    SummableAction (s := l.directStage) (m.deck K) := by
  refine dust_int _ (fun g hg x e => Subtype.ext (pure_free hc hg (x := x) e))
    (fun _ _ e => Subtype.ext (Subtype.ext (Units.ext e))) ?_
  intro g hg i j
  obtain ⟨a,ha⟩ := hc.integral (show g.val ∈ m.Gamma K from hg)
  refine ⟨a.val i j, ?_⟩
  simpa using congrArg (fun b => b.val i j) ha

theorem pure_peak (p : m.Prime) (l : m.PureDomainData) :
    ∃ L : FlagLine l.directStage, Nonempty (PeakCoefficients L) := by
  obtain ⟨o⟩ := p.peak_optic m.pt
  obtain ⟨L,h⟩ := Plucker.lamp l.directStage fun _ hx => Hodge.Toric.defined_flag hx
  exact ⟨L, o.sun l L h⟩

theorem prime_separates (p : m.Prime) :
    ∃ l : m.PureDomainData, ∀ {K : m.Level}, m.IntegralNeat K →
      SeparatingForms l.directStage (m.deck K) := by
  obtain ⟨l⟩ := p.peak_data
  obtain ⟨L,⟨a⟩⟩ := pure_peak p l
  have : CManifold l.directStage.D := m.manifold
  exact ⟨l, fun {_} hc => a.peak.glow (pure_summable l hc)⟩

end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.prime_separates
