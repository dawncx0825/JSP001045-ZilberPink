import JSP1045.PinkGrowthRetreat
import OAI.AlgebraicGeometry.ZilberPink.Pink.LinearCharts

/-! Comparing the same half-plane in several prime targets. Their base
points need not match the image of the base point of the source. -/
noncomputable section
namespace JSP1045.PinkGrowth
open OAI.AlgebraicGeometry.ZilberPink Pink PurePeriod
open OAI.NumberTheory.Transcendence Groups Set Matrix Analytic
open QGrp Hodge PointedDomain
attribute [local instance 100] LieRing.ofAssociativeRing
open scoped Matrix.Norms.Operator

variable {m : PointedDomain} {N : m.Level}

structure MappedLine (m : PointedDomain) (N : m.Level) where
  target : PointedDomain
  data : target.PureDomainData
  f : m.Hom target
  c : target.moves
  base : c • target.pt = f.onDom m.pt
  level : target.Level
  arith : ∀ g ∈ m.Gamma N, f.φ g ∈ target.Gamma level
  line : FlagLine data.directStage

namespace MappedLine
variable (p : MappedLine m N)

abbrev group := p.target.deck p.level
def push (g : m.moves) : p.target.moves :=
  (⟨p.f.φ g.val,p.f.moves g.property⟩ : p.target.moves) * p.c

lemma continuous : Continuous p.push :=
  ((p.f.φ.continuous.comp continuous_subtype_val).subtype_mk _).mul continuous_const

lemma at_origin (g : m.moves) :
    p.push g • p.target.pt = p.f.onDom (g • m.pt) := by
  rw [push,mul_smul,p.base]
  exact (p.f.act g.property m.pt).symm

def axis : m.P.lie →ₗ[ℂ] p.target.P.lie :=
  (p.target.P.ad p.c.val⁻¹).comp p.f.φ.d.toLinearMap

lemma axis_br (x y) : p.axis ⁅x,y⁆ = ⁅p.axis x,p.axis y⁆ := by
  change p.target.P.ad _ (p.f.φ.d ⁅x,y⁆) = _
  rw [LieHom.map_lie]
  exact (lieConj p.c.val⁻¹).map_lie _ _

lemma axis_mem (r : m.P.Red) {x : m.P.lie} (hx : x ∈ m.D.V) :
    p.axis x ∈ p.target.D.V := by
  have d : x - m.P.lieCc x ∈ m.D.stain.skin := (m.D.stain.mem_steamL _).mp hx
  rw [eq_bot_of_drop r m.D.drop,QSub.skin_bot,Submodule.mem_bot,sub_eq_zero] at d
  have rc : p.c.val⁻¹ ∈ p.target.P.pts ℝ :=
    inv_mem (p.data.real ▸ p.target.moves_le p.c.property)
  apply p.target.D.stain.clear_le
  change p.target.P.lieCc (p.target.P.ad p.c.val⁻¹ (p.f.φ.d x)) =
    p.target.P.ad p.c.val⁻¹ (p.f.φ.d x)
  rw [p.target.P.lieCc_ad,p.target.P.real_iff.mp rc,← p.f.φ.d_cc,← d]

lemma bound :
    ∃ B : ℝ, 0 < B ∧ ∀ v : m.P.lie, ‖(p.axis v).val‖ ≤ B * ‖v.val‖ := by
  obtain ⟨q,hq⟩ := m.P.inLie.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (fun _ _ e => Subtype.ext e))
  let T := ((p.target.P.inLie.comp p.axis).comp q).toContinuousLinearMap
  obtain ⟨B,h,b⟩ := T.bound
  refine ⟨B,h,fun v => ?_⟩
  have k := b (m.P.inLie v)
  change ‖p.target.P.inLie (p.axis (q (m.P.inLie v)))‖ ≤ _ at k
  rw [show q (m.P.inLie v) = v from DFunLike.congr_fun hq v] at k
  exact k

variable {h e : m.P.lie} (r : m.P.Red) (hh : h ∈ m.D.V) (he : e ∈ m.D.V)

lemma flow (t : ℝ) :
    (realFlow (p.axis_mem r hh) t).val =
      p.c.val⁻¹ * p.f.φ (realFlow hh t).val * p.c.val := by
  change p.target.P.ex (t • p.target.P.ad p.c.val⁻¹ (p.f.φ.d h)) = _
  rw [push_flow,← Complex.coe_smul,← map_smul,p.target.P.ex_ad,inv_inv,Complex.coe_smul]

lemma push_lift (g : m.moves) (z : ℂ) :
    p.push (realLift hh he g z) =
      realLift (p.axis_mem r hh) (p.axis_mem r he) (p.push g) z := by
  apply Subtype.ext
  change p.f.φ (g.val * ((realFlow he _).val * (realFlow hh _).val)) * p.c.val =
    p.f.φ g.val * p.c.val * ((realFlow (p.axis_mem r he) _).val *
      (realFlow (p.axis_mem r hh) _).val)
  rw [map_mul,map_mul,p.flow r he,p.flow r hh]
  group

lemma pushed_hol (br : ⁅h,e⁆ = e) (day : h - Complex.I • e ∈ (m.h m.pt).day)
    (g : m.moves) (z : ℂ) (hz : 0 ≤ z.re) :
    HolAt (fun w => realLift (p.axis_mem r hh) (p.axis_mem r he) (p.push g) w • p.target.pt) z := by
  simp only [← p.push_lift r hh he g,p.at_origin]
  exact (p.f.hol _).comp (realLift_hol hh he br _ day g z hz)

include r in
theorem read_lift (M : ℝ) :
    ∃ B : ℝ, ∀ {H E : m.P.lie} (hH : H ∈ m.D.V) (hE : E ∈ m.D.V),
      ⁅H,E⁆ = E → H - Complex.I • E ∈ (m.h m.pt).day → ‖H.val‖ ≤ M → ‖E.val‖ ≤ M →
      ∀ g : m.moves, ∃ q : Ray p.line (fun _ => 0) B (p.push g),
        ∀ z, q.l z = p.push (realLift hH hE g z) := by
  obtain ⟨a,ha,b⟩ := p.bound
  obtain ⟨B,d⟩ := MatrixRay.for_line_exact p.line
    (Real.exp (‖Complex.I / 2‖ * (a*M)) * Real.exp (‖-Real.log 2‖ * (a*M)))
  refine ⟨B,fun {H E} hH hE br day hbound ebound g => ?_⟩
  have t := (p.axis_br H E).symm.trans (congrArg p.axis br)
  have hs := p.axis_mem r hH
  have es := p.axis_mem r hE
  have : Nonempty p.target.P.n := p.data.nonempty
  let y : MatrixRay p.data.directStage (fun _ => 0)
      (Real.exp (‖Complex.I / 2‖ * (a*M)) * Real.exp (‖-Real.log 2‖ * (a*M))) (p.push g) :=
    ⟨realLift hs es (p.push g),realLift_one hs es _,p.pushed_hol r hH hE br day g,
      realLift_poly hs es _ t p.data,fun _ => by simp,
      back _ _ (p.push g),regular_back _ t,back_imag hs es _,
      adjust _ _,adjust_bound ((b _).trans (mul_le_mul_of_nonneg_left hbound ha.le))
        ((b _).trans (mul_le_mul_of_nonneg_left ebound ha.le)),adjust_normal _⟩
  obtain ⟨q,eq⟩ := d y
  exact ⟨q,fun z => (congrFun eq z).trans (p.push_lift r hH hE g z).symm⟩

end MappedLine
end JSP1045.PinkGrowth
#print axioms JSP1045.PinkGrowth.MappedLine.read_lift
