import JSP1045.PrymNodePairFrame
import JSP1045.PrymNodeLastAxis
noncomputable section
set_option maxHeartbeats 265000
namespace JSP1045.Prym.WholeCover
open AlgebraicGeometry CategoryTheory Scheme Filter Topology
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems Analytic
open OAI.AlgebraicGeometry.ZilberPink Jacobi
open Neck
local notation "D" => ℂ × ℂ
variable {K J : Hall} {X : SchFT K.A} {L : X.X.Line} {s h : X.X.Raw}
    {W : BranchSystem L s h X.π} {u : Pass J K} {C : FreeBase (hallChart J) W.ι}
    (F : WholeCover W u C)
open Near.Vary
open scoped unitInterval
variable (Q : ℂ × I → (Sp C.Y.A).pt ℂ) (T : D → F.curve.X.pt ℂ)
    (τ : D → ℂ)

structure FinalDisk : Prop where
  hol : HolAt T 0
  axis : LastAxis F.curve.π.pt Q T τ
  central : ∀ᶠ z in 𝓝 (0:D), z.2 = 0 → F.totalTime (T z) = 0

variable {F Q T τ}

lemma FinalDisk.flip (e : F.FinalDisk Q T τ) :
    F.FinalDisk Q (F.totalFlip ∘ T) τ := by
  have eq (z) : F.curve.π.pt ((F.totalFlip ∘ T) z) = F.curve.π.pt (T z) := by
    change F.curve.π.pt (F.flip.hom.pt (T z)) = _
    rw [← pt.pt_comp,F.flip.over]
  refine ⟨(F.flip.hom.regAt_pt _).comp e.hol,
    ⟨e.axis.hol,e.axis.zero,e.axis.dense,e.axis.project.mono fun z h => (eq z).trans h⟩,?_⟩
  filter_upwards [e.central] with z hz h
  exact (congrArg (Near.time C) (eq z)).trans (hz h)

lemma final_line {x : F.curve.X.pt ℂ} (c : StripChart F.totalTime F.curve.π.pt Q x)
    (hc : HolAt (c.lift 1) 0) : F.FinalDisk Q (c.lift 1) Prod.snd := by
  refine ⟨hc,c.final_axis,?_⟩
  exact (last_parameter.eventually (c.time 1)).mono fun _ e h => e.trans h

lemma final_neck {x : F.curve.X.pt ℂ} (c : BridgeChart F.totalTime F.curve.π.pt Q F.totalFlip x)
    (hc : F.PathRoot c) : F.FinalDisk Q (c.lift 1) Neck.time := by
  refine ⟨hc.1,c.final_axis,?_⟩
  filter_upwards [last_parameter.eventually (c.time 1)] with z hz h
  exact hz.trans (by rw [h,mul_zero])

lemma final_symmetry {x : F.curve.X.pt ℂ} (c : BridgeChart F.totalTime F.curve.π.pt Q F.totalFlip x) :
    ∀ᶠ z in 𝓝 (0:D), (F.D.p ≫ F.q).pt (c.lift 1 z.swap) = (F.D.p ≫ F.q).pt (c.lift 1 z) := by
  filter_upwards [c.final_deck] with z hz
  rw [hz]
  change (F.D.p ≫ F.q).pt (F.flip.hom.pt _) = _
  erw [← pt.pt_comp,F.flip_proj]
  rfl

end JSP1045.Prym.WholeCover
#print axioms JSP1045.Prym.WholeCover.FinalDisk.flip
