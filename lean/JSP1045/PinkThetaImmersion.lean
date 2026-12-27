/-
SPDX-License-Identifier: Apache-2.0
Projective ratio argument adapted from OpenAI/math
25d68c071b4859f800ddbe07a3d51f37830104d2,
OAI/NumberTheory/Transcendence/MixedTate/Jets/ThetaAtlas.lean.
-/
import JSP1045.PinkThetaTangent
import OAI.NumberTheory.Transcendence.MixedTate.Jets.ThetaSpec
import OAI.NumberTheory.Transcendence.Geo.An.CP
import OAI.NumberTheory.Transcendence.Geo.An.IFT

/-! A fixed finite system giving a relative immersion over every period. -/
noncomputable section
namespace JSP1045.Jacobi
open Matrix OAI.NumberTheory.Transcendence Exponential.Siegel ThetaSpace
open Filter Topology Analytic AlgebraicGeometry.PSpace
open scoped Matrix.Norms.Elementwise MixedTate.Jets
variable {g : ℕ} {τ : Mat g} [BasisBounds.{0}] (G : Grid g)

local instance pairModel : IsHolModel (PairSpace g) :=
  inferInstanceAs (IsHolModel ((Fin g → Fin g → ℂ) × (Fin g → ℂ)))
local instance graphModel (ι : Type) [Fintype ι] : IsHolModel (Mat g × (ι → ℂ)) :=
  inferInstanceAs (IsHolModel ((Fin g → Fin g → ℂ) × (ι → ℂ)))

def thetaVec (q : PairSpace g) : G.I → ℂ := fun i => θχ i.val q.1 q.2
def thetaPoint (q : PairSpace g) := CP.proj (thetaVec G q)

lemma thetaVec_ne (h : IsSiegel τ) (z : V g) : thetaVec G (τ,z) ≠ 0 := by
  obtain ⟨i,hi⟩ := grid_nonzero G h z
  exact fun e => hi (congrFun e i)

lemma thetaPoint_hol (h : IsSiegel τ) (z : V g) : HolAt (thetaPoint G) (τ,z) :=
  (CP.regAt_proj (thetaVec_ne G h z)).comp
    (holAt_of_analyticAt (f := thetaVec G) (.pi fun i => h.analyticAt_θχ_uncurry i.val z))

theorem thetaPoint_imm (h : IsSiegel τ) (z : V g) :
    HolImmersionAt (fun q : PairSpace g => (q.1,thetaPoint G q)) (τ,z) := by
  let x : PairSpace g := (τ,z)
  obtain ⟨b,hb⟩ := Function.ne_iff.mp (thetaVec_ne G h z)
  have hc := (CP.rep_proj (thetaVec_ne G h z)).inChart_iff.mpr (isUnit_iff_ne_zero.mpr hb)
  have hn : HolAt (fun p : Mat g × CP G.I => (p.1,normVec b p.2)) (τ,thetaPoint G x) :=
    regAt_fst.prodMk ((CP.regAt_normVec hc).comp
      (f := Prod.snd) (x := (τ,thetaPoint G x)) regAt_snd)
  have hm : HolAt (fun q : PairSpace g => (q.1,thetaPoint G q)) x :=
    regAt_fst.prodMk (thetaPoint_hol G h z)
  refine HolImmersionAt.of_comp (f := fun q : PairSpace g => (q.1,thetaPoint G q)) hn hm
    (@HolImmersionAt.of_fderiv_injective (PairSpace g) _ _ _ _ pairModel (Mat g × (G.I → ℂ)) _ _ _ _ (graphModel G.I) _ _ _ _ (hn.comp (f := fun q : PairSpace g =>
      (q.1,thetaPoint G q)) hm) ?_)
  let r (i : G.I) q := thetaVec G q i / thetaVec G q b
  have ha (i : G.I) : AnalyticAt ℂ (fun q => thetaVec G q i) x :=
    h.analyticAt_θχ_uncurry i.val z
  have he : (fun q : PairSpace g => (q.1,normVec b (thetaPoint G q))) =ᶠ[𝓝 x]
      (fun q => (q.1,fun i => r i q)) := by
    filter_upwards [(ha b).continuousAt.eventually_ne hb] with q hq
    have hp : Rep (thetaPoint G q) (thetaVec G q) := CP.rep_proj (fun e => hq (congrFun e b))
    exact Prod.ext rfl (funext fun i => (eq_div_iff hq).mpr ((mul_comm ..).trans
      (hp.mul_normVec (hp.inChart_iff.mpr (isUnit_iff_ne_zero.mpr hq)) i)))
  have hd (i) : HasFDerivAt (r i) (fderiv ℂ (r i) x) x :=
    ((ha i).div (ha b) hb).differentiableAt.hasFDerivAt
  change Function.Injective (fderiv ℂ (fun q : PairSpace g => (q.1,normVec b (thetaPoint G q))) x)
  erw [he.fderiv_eq, ((ContinuousLinearMap.fst ℂ (Mat g) (V g)).hasFDerivAt.prodMk (hasFDerivAt_pi.mpr hd)).fderiv]
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨u,v⟩ hv
  have hu : u = 0 := congrArg Prod.fst hv
  subst u
  let D (i) := fderiv ℂ (fun q => thetaVec G q i) x (0,v)
  have ht (i) : D i = D b / thetaVec G x b * thetaVec G x i := by
    have h0 : fderiv ℂ (r i) x (0,v) = 0 := congrFun (congrArg Prod.snd hv) i
    have e := fderiv_ratio_mul (ha i) (ha b) hb (0,v)
    rw [div_mul_eq_mul_div,eq_div_iff hb,mul_comm,mul_comm (D b)]
    exact sub_eq_zero.mp (e.symm.trans (mul_eq_zero_of_right _ h0))
  refine Prod.ext rfl (grid_detect G h z v (D b / thetaVec G x b) ?_)
  intro i
  have a := (h.analyticAt_θχ_uncurry i.val z).differentiableAt.hasFDerivAt.comp
    (f := fun y => (τ,y)) z ((hasFDerivAt_const τ z).prodMk (hasFDerivAt_id (𝕜 := ℂ) z))
  exact (show fderiv ℂ (θχ i.val τ) z v = D i from DFunLike.congr_fun a.fderiv v).trans (ht i)

end JSP1045.Jacobi
#print axioms JSP1045.Jacobi.thetaPoint_imm
