/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math (OpenAI and contributors).
https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Jacobi/GrowthData/FractionalBound.lean
Changes for JSP1045. Slit bounds for a good coefficient on an induction chart.
-/
import JSP1045.PrymAxisMild
import JSP1045.PrymAxisRadius
import OAI.AlgebraicGeometry.ZilberPink.Jacobi.FourierJacobi.Height

noncomputable section
set_option maxHeartbeats 340000
namespace JSP1045.Prym.Disk
open Matrix OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Analytic Geo
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients GrowthData PurePeriod AG
open Lattice.Chart Filter _root_.Topology Set
variable {S J : Hall} {b : CurveInduction S} [Fintype b.ι]
    {o : Hom J b.Y.H} {k : ℕ} (A : Axes b o (radius b o k))
    {X : Type} [SACoord X] {g : Growth X} {x : X → J.Mark} {w : X → ℂ}

def rim (b : CurveInduction S) (o : Hom J b.Y.H) (k : ℕ) (s : J.Mark) := radius b o k s / 4

include A
lemma Axes.rim_pos (s) : 0 < rim b o k s := div_pos (A.pos _) (by norm_num)

lemma Axes.rim_lt (s) : rim b o k s < radius b o k s / 2 := by
  unfold rim
  linarith [A.pos s]

lemma Axes.slit (m : Mild b.Y.H g.base (fun i => o.pt (J.loc (x i))))
    (d : ∀ i, ‖w i‖ = rim b o k (x i)) (sq : SA univ w) (s : Bool) :
    let z i := slitLog s (w i)
    let p i := A.a (x i) (z i)
    Soft ⊤ g.base z ∧ SemialgebraicMark p ∧ g.marks p := by
  have inv : Soft ⊤ g.base (fun i => (rim b o k (x i))⁻¹) := by
    simp only [rim,radius,inv_div,div_inv_eq_mul]
    exact (Soft.const _).mul (m.press.pow _)
  have ne i : w i ≠ 0 := norm_pos_iff.mp ((d i).symm ▸ A.rim_pos _)
  have eq i : Puiseux.q (slitLog s (w i)) = w i := e_slit _ (ne i)
  have lt i : ‖w i‖ < radius b o k (x i) := by
    rw [d]
    exact (A.rim_lt _).trans (half_lt_self (A.pos _))
  constructor
  · refine ((Soft.const (1:ℝ)).add
      ((Soft.const (2*Real.pi)⁻¹).mul inv)).of_le (.of_forall fun i => ?_)
    refine (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add (re_slitLog _ _) ?_)
    have pos := A.rim_pos (x i)
    have small : radius b o k (x i) ≤ 1 :=
      inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_two.trans (pressure_two _ _)))
    have n := Real.log_nonpos pos.le (show rim b o k (x i) ≤ 1 by unfold rim;linarith)
    rw [im_slit _ (ne i),d,abs_of_nonneg (mul_nonneg (by positivity) (neg_nonneg.mpr n)),
      ← Real.log_inv]
    exact mul_le_mul_of_nonneg_left (Real.log_le_self (by positivity)) (by positivity)
  · refine lift_mild m sq (fun i => A.ok _ _ (lt i)) ?_ ne ?_ ?_
    · intro i
      change J.loc (x i) (o.ψ b.t) = 0
      rw [A.zero,map_zero]
    · exact inv.of_le (.of_forall fun i => by simp [norm_inv,d])
    · intro i
      exact ((A.lift (x i) _ (show ‖Puiseux.q (slitLog s (w i))‖ < _ by rw [eq]; exact lt i)).2).trans
        (congrArg (axis b _) (eq i))
end JSP1045.Prym.Disk
#print axioms JSP1045.Prym.Disk.Axes.slit
