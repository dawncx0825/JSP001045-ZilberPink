import JSP1045.PrymAxisClear
import JSP1045.PrymAxisVariation

/-! An actual algebraic connection for the central comparison matrix,
obtained by extracting a single coefficient of a cleared numerator. -/
noncomputable section
set_option maxHeartbeats 450000
namespace JSP1045.Prym.Disk.Extension
open Matrix OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients HodgeMetric Transport
open Lattice.Chart Coordinates Filter _root_.Topology Set KaehlerDifferential
open scoped Matrix.Norms.Operator
variable {S J : Hall} {b : CurveInduction S} [Fintype b.ι]
    {o : Hom J b.Y.H} {r : J.Mark → ℝ}
    {n : Type} [DecidableEq n] [Fintype n] {V : Coeff (H b) n}
    {A : Axes b o r} (E : Extension A V) (good : V.Good)

def slope (g : Plot J) (w : ℂ) :=
  (E.F (g.pt 0) w)⁻¹.val * deriv (E.sheet g.pt w) 0

include good

lemma slope_limit (g : Plot J) :
    Tendsto (E.slope g) (𝓝[≠] 0) (𝓝 (E.slope g 0)) := by
  have c : ContinuousAt (fun w => E.F (g.pt 0) w) 0 :=
    Units.isOpenEmbedding_val.isEmbedding.continuousAt_iff.mpr
      (E.diff (g.pt 0) 0 (by rw [norm_zero];exact half_pos (A.pos _))).self_of_nhds.continuousAt
  exact ((Units.continuous_val.continuousAt.comp c.inv).tendsto.mono_left nhdsWithin_le_nhds).mul
    (E.convergence good g).2

lemma slope_eq (g : Plot J) {k U} (h : Cleared b V k U) (i j : n) :
    (E.slope g 0) i j = (Disk.forms b o k U).map g.hit i j := by
  symm
  apply form_eq g i j A.zero
  have p := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (E.slope_limit good g) i) j
  apply p.congr'
  have l : 0 < r (g.pt 0) / 2 := half_pos (A.pos _)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    ((continuous_norm.tendsto _).eventually (gt_mem_nhds (show ‖(0:ℂ)‖ < r (g.pt 0) / 2 by rwa [norm_zero])))]
    with w hw hsmall
  obtain ⟨z,rfl⟩ := q_surj (show w ≠ 0 from hw)
  have hz : ‖Puiseux.q z‖ < r (g.pt 0) := hsmall.trans (half_lt_self (A.pos _))
  have eq : E.slope g (Puiseux.q z) = V.omega.map ((A.side g.glass hz).tangentAt rfl 1) := by
    unfold slope
    erw [(E.tangent good g.glass (show ‖Puiseux.q z‖ < r (g.pt 0) / 2 from hsmall)).deriv]
    rw [sheet,← Matrix.mul_assoc,Units.inv_mul,Matrix.one_mul]
  exact (congrArg (fun M : Matrix n n ℂ => M i j) eq).trans (A.cleared h g hz i j)

theorem connection :
    ∃ ω : Matrix n n Ω[J.A⁄ℚ], ∀ g : Plot J,
      HasDerivAt (fun v => (E.F (g.pt v) 0).val) ((E.F (g.pt 0) 0).val * ω.map g.hit) 0 := by
  obtain ⟨k,U,h⟩ := clear_side b V
  refine ⟨Disk.forms b o k U,fun g => ?_⟩
  rw [← Matrix.ext (E.slope_eq good g h),slope,← Matrix.mul_assoc,Units.mul_inv,Matrix.one_mul]
  exact (E.convergence good g).1.hasDerivAt

end JSP1045.Prym.Disk.Extension
#print axioms JSP1045.Prym.Disk.Extension.connection
