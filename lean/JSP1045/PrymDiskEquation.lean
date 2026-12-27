/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math (OpenAI and contributors)
https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/HodgeMetric/Untwist.lean
Changes for JSP1045. Work directly on a local analytic disk with a rational
turn, without assuming a global polynomial boundary presentation.
-/
import JSP1045.PrymGrowth

noncomputable section
namespace JSP1045.Prym.Disk
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix Groups
open OAI.AlgebraicGeometry.ZilberPink HodgeMetric Transport
open Filter _root_.Topology NormedSpace
open scoped Matrix.Norms.Elementwise Real

variable {n : Type} [DecidableEq n] [Fintype n] {r : ℝ} {P : ℂ → GL n ℂ}
    {T : GL n ℚ} {A : ℂ → Matrix n n ℂ}

abbrev θ := (2 * π * Complex.I : ℂ)
abbrev logTurn (T : GL n ℚ) := (nilLog T).map (algebraMap ℚ ℂ)

structure Equation (P : ℂ → GL n ℂ) (A : ℂ → Matrix n n ℂ) (T : GL n ℚ) (r : ℝ) : Prop where
  pos : 0 < r
  pole : AnalyticAt ℂ A 0
  nil : IsNilpotent (A 0)
  diff (z : ℂ) : ‖Puiseux.q z‖ < r → HasDerivAt (fun w => (P w).val)
    ((P z).val * (θ • A (Puiseux.q z))) z
  step (z : ℂ) : ‖Puiseux.q z‖ ≤ r → (P (z+1)).val =
    T.val.map (algebraMap ℚ ℂ) * (P z).val

theorem Equation.extend (h : Equation P A T r) :
    ∃ F : ℂ → GL n ℂ, IsNilpotent (nilLog T) ∧
      θ • ((F 0).val * A 0) = logTurn T * (F 0).val ∧
      (∀ z, ‖Puiseux.q z‖ ≤ r → (P z).val = wave (logTurn T) z * (F (Puiseux.q z)).val) ∧
      ∀ w, ‖w‖ < r → AnalyticAt ℂ (fun w => (F w).val) w := by
  have small : ∀ᶠ z in comap Puiseux.q (𝓝 0), ‖Puiseux.q z‖ < r :=
    tendsto_comap.eventually ((continuous_norm.tendsto 0).eventually
      (gt_mem_nhds (by simpa using h.pos : ‖(0 : ℂ)‖ < r)))
  have an : ∀ z, ‖Puiseux.q z‖ < r → AnalyticAt ℂ (fun w => (P w).val) z := by
    intro z hz
    apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
    filter_upwards [((Puiseux.continuous_q.norm).tendsto z).eventually (gt_mem_nhds hz)]
      with w hw using (h.diff w hw).differentiableAt
  obtain ⟨nil,ex,G,g,u,res,raw⟩ := logForm (P := fun w => (P w).val) h.pole h.nil
    (small.mono fun z hz => ⟨(P z).isUnit,h.diff z hz⟩) T
    (small.mono fun z hz => h.step z hz.le)
  obtain ⟨F,e,f,a⟩ := descend (logTurn T) an (fun z hz => by
    change exp (logTurn T) = _ at ex
    rw [ex];exact h.step z hz) g u raw
  exact ⟨F,nil,by rw [e];exact res,f,a⟩

end JSP1045.Prym.Disk
#print axioms JSP1045.Prym.Disk.Equation.extend
