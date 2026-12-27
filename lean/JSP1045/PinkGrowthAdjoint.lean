import OAI.AlgebraicGeometry.ZilberPink.Pink.SimpleFactors
import JSP1045.PinkGrowthIntegral
import OAI.AlgebraicGeometry.ZilberPink.Pink.RationalAction

/-! The adjoint representation in the integral Lie frame. -/
noncomputable section
namespace JSP1045.PinkGrowth.LieFrame
open Set Matrix OAI.AlgebraicGeometry.ZilberPink.Pink
open OAI.NumberTheory.Transcendence Groups Module QGrp
attribute [local instance 100] LieRing.ofAssociativeRing

variable {G : QGrp} {ι : Type} [Fintype ι] [DecidableEq ι] (b : LieFrame G ι)

def action : Representation ℂ G (ι → ℂ) where
  toFun g := b.b.equivFun.conj (G.ad g)
  map_one' := by
    ext v i
    simp [LinearEquiv.conj_apply, Pi.single_apply, eq_comm]
  map_mul' g h := by
    ext v i
    simp [LinearEquiv.conj_apply]

lemma action_regular : CoeffRegular b.action :=
  coeffRegular_iff.mpr fun v =>
    (coeffRegular_adjointRep.orbit (b.b.equivFun.symm v)).map b.b.equivFun.toLinearMap

lemma action_gal (σ g v) :
    b.action (G.gal σ g) (twist σ v) = twist σ (b.action g v) := by
  change b.b.equivFun (G.ad _ (b.b.equivFun.symm _)) =
    twist σ (b.b.equivFun (G.ad _ (b.b.equivFun.symm _)))
  rw [← b.r.twist,← G.lieGal_ad,b.r.coord]

def rep : G.Rep ι := ofAction b.action b.action_regular b.action_gal

lemma rep_eq (g : G) (v : G.lie) :
    (b.rep.rep g).val *ᵥ b.b.equivFun v = b.b.equivFun (G.ad g v) := by
  change (gl ι).mat (b.rep g) *ᵥ _ = _
  rw [← stdOp_eq,rep,stdOp_ofAction]
  change b.b.equivFun (G.ad _ (b.b.equivFun.symm _)) = _
  rw [b.b.equivFun.symm_apply_apply]

theorem injective (c : G.AdjointReductive) : Function.Injective b.rep := by
  apply (injective_iff_map_eq_one b.rep.hom).mpr
  intro g e
  apply Subgroup.mem_bot.mp
  apply c.centerless.le
  refine (center_iff c.conn _).mpr fun v => b.b.equivFun.injective ?_
  rw [← b.rep_eq]
  change (gl ι).mat (b.rep g) *ᵥ _ = _
  rw [e,(gl ι).mat_one,one_mulVec]

lemma rep_real (g : G) (hg : g ∈ G.pts ℝ) (v : RealLie G) :
    (b.rep.rep g).val *ᵥ (Complex.ofReal ∘ b.e.equivFun v) =
      Complex.ofReal ∘ b.e.equivFun (adR g hg v) := by
  have e (w : RealLie G) : Complex.ofReal ∘ b.e.equivFun w = b.b.equivFun w.val :=
    funext (b.coord w)
  rw [e,e,b.rep_eq]
  rfl

end JSP1045.PinkGrowth.LieFrame
#print axioms JSP1045.PinkGrowth.LieFrame.injective
