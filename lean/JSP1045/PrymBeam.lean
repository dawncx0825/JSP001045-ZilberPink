/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math (OpenAI and contributors).
https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodSystems/PolarizationContinuation.lean
Changes for JSP1045. Work directly with marked panels and holomorphic germs.
Derive local intersection ranks from mixed Hodge convergence. Retain the
Deligne decomposition argument without the polarization assumptions.
-/
module
public import JSP1045.PrymBeamBase
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.HorizontalFlags
import OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds.MixedFamilies
import OAI.NumberTheory.Transcendence.MumfordTate.H.HorizontalGraded

public noncomputable section
namespace JSP1045.Prym.Polar
open OAI.NumberTheory.Transcendence Groups Filter Module MumfordTate.H.VHS
open PeriodBounds PeriodBounds.MarkedSystems
open scoped _root_.Topology Matrix.Norms.Elementwise

variable {H : Hall} {n : Type} [DecidableEq n] [Fintype n]
variable {ℓ : ℕ} [Fact ℓ.Prime] {V : Panel ℓ H n} {g : ℂ → H.Mark} {z : ℂ}

private theorem beam_intersection (h : V.Sound) (a : Glass g z) (w p : ℤ) :
    Beams z (fun t => (V.fiber (g t)).W w ⊓ (V.fiber (g t)).F p) := by
  let M := V.fiber ∘ g
  have motion : SchwarzBounds.Motion M z :=
    ⟨Eventually.of_forall fun t => V.weight (g t) (g z), h.horizontal g z a.cont a.hol⟩
  let A := (M z).W w
  have eq (t r) :
      (((M t).F r ⊓ A).map LinearMap.id) = (M t).W w ⊓ (M t).F r := by
    rw [Submodule.map_id, show (M t).W = (M z).W from V.weight _ _, inf_comm]
  have hor : Horizontal (fun t r => (M t).W w ⊓ (M t).F r) z := by
    simp_rw [← eq]
    refine motion.horizontal.graded (U := ⊥) (M z).opposed.antiF
      ?_ (fun _ => .of_forall fun _ => by rw [inf_bot_eq, inf_bot_eq]) _ (by simp)
    intro r
    filter_upwards [motion.hodgeConvergence.numbersWF] with t ht
    rw [inf_comm _ A, inf_comm _ A]
    have hr := ht w r
    rw [show (M t).W = (M z).W from V.weight _ _] at hr
    exact hr
  intro v hv
  obtain ⟨s,l,e,_⟩ := hor.lift p v hv
  exact ⟨s,e,l.hol.restrictScalars,l.mem⟩

/-- Real analyticity of the Hodge torus on a disk of any sound mixed panel. -/
theorem beam_action {D : Set ℂ} (h : V.Sound) (a : ∀ z ∈ D, Glass g z) (u : HT) :
    AnalyticOnNhd ℝ (fun z => ((V.fiber (g z)).action u).val) D := by
  intro y hy
  let M := V.fiber ∘ g
  have f (r p) : Beams y (fun t => (M t).W r ⊓ (M t).F p) :=
    beam_intersection h (a y hy) r p
  have b (r p) : Beams y (fun t => (M t).W r ⊓ conjSub ((M t).F p)) := by
    simpa only [InfHomClass.map_inf, MHS.conjSub_W] using (f r p).conj
  refine Beams.action (L := fun i t => (M t).piece i) ?_ (M y).iSup_piece _
    (fun _ => ⟨_, Eventually.of_forall fun t _ l => (M t).action_mulVec u l⟩)
  rintro ⟨p,q⟩
  have tail : Beams y (fun t =>
      deligneTail (M t).W (fun r => conjSub ((M t).F r)) (p + q) p) :=
    Beams.iSup fun _ => Beams.iSup fun _ => b _ _
  refine (f (p + q) p).transverse_in ((b (p + q) q).sup tail) ((M y).W (p + q))
    (.of_forall fun t => ?_)
  rw [sup_comm (_ ⊓ conjSub _), ← sup_assoc, (M t).opposed.sup_tail,
    sup_eq_left.mpr inf_le_left]
  exact congrFun (V.weight (g t) (g y)) _

end JSP1045.Prym.Polar
#print axioms JSP1045.Prym.Polar.beam_action
