import JSP1045.PrymNodeFinalDisk
import JSP1045.PrymNodeJointKit
import JSP1045.PrymNodeArcTest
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
attribute [local implicit_reducible] WholeCover.curve
local notation "𝓕" => 𝓝[>] (0:ℝ)
variable {Q : ℂ × I → (Sp C.Y.A).pt ℂ} {a : PathTest (F.curve.X.pt ℂ)}

theorem realized_of_final (stable : Set.MapsTo F.totalFlip a.window a.window)
    (line : ∀ (T : D → F.curve.X.pt ℂ) v, F.FinalDisk Q T Prod.snd → T 0 ∈ a.window →
      F.Framed T v → (T 0).eval (F.scaledRoot v) ≠ 0 → ∀ᶠ R in 𝓕, LineTest a.check T R)
    (neck : ∀ (T : D → F.curve.X.pt ℂ) v k, F.FinalDisk Q T Neck.time → T 0 ∈ a.window →
      F.NeckFrame T v k → (∀ᶠ z in 𝓝 (0:D), T z.swap = F.totalFlip (T z)) →
      ∀ᶠ R in 𝓕, NeckTest a.check T R) :
    F.Realized Q a := by
  constructor
  · intro x hx _ nx c hc
    by_cases xw : x ∈ a.window
    · have hw : c.lift 1 0 ∈ a.window := by rw [c.center]; exact xw
      obtain ⟨v,hv⟩ := (L⁻¹).exists_frame' (F.q (F.D.p x.support))
      have fr : F.Framed (c.lift 1) v.val := by
        refine ⟨?_,v.isUnit⟩
        rw [c.center]
        exact hv
      have nz : (c.lift 1 0).eval (F.scaledRoot v.val) ≠ 0 := by
        rw [c.center]
        exact F.scaled_ne_zero v.isUnit hx nx
      have nz' : (F.totalFlip (c.lift 1 0)).eval (F.scaledRoot v.val) ≠ 0 := by
        rw [F.flip_scaled]
        exact neg_ne_zero.mpr nz
      have h := final_line c hc
      filter_upwards [line _ _ h hw fr nz,line _ _ h.flip (stable hw) fr.flip nz'] with R l r
      exact ordinary_of_tests fun _ => ⟨l,r⟩
    · exact .of_forall fun _ h => (xw h).elim
  · intro x _ c hc
    by_cases xw : x ∈ a.window
    · have hw : c.lift 1 0 ∈ a.window := by rw [c.center]; exact xw
      obtain ⟨v,k,fr⟩ := hc.neckFrame
      have h := final_neck c hc
      have eq : ∀ᶠ z in 𝓝 (0:D), F.totalFlip (c.lift 1 z.swap) =
          F.totalFlip (F.totalFlip (c.lift 1 z)) :=
        c.final_deck.mono fun _ hz => congrArg F.totalFlip hz
      filter_upwards [neck _ _ _ h hw fr c.final_deck,neck _ _ _ h.flip (stable hw) fr.flip eq]
        with R l r
      exact branch_of_tests fun _ => ⟨l,r⟩
    · exact .of_forall fun _ h => (xw h).elim

end JSP1045.Prym.WholeCover
#print axioms JSP1045.Prym.WholeCover.realized_of_final
