import JSP1045.PrymAxisTurn

/-! The global turn determines the untwisted limit at every mark.
This also records the rational row giving the quotient in these coordinates. -/
noncomputable section
set_option maxHeartbeats 450000
namespace JSP1045.Prym.Disk
open Matrix OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Groups
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients HodgeMetric Transport
open Lattice.Chart Coordinates Filter _root_.Topology Set
open scoped Matrix.Norms.Elementwise
local notation "η" => algebraMap ℚ ℂ
variable {S J : Hall} {b : CurveInduction S} [Fintype b.ι]
    {o : Hom J b.Y.H} {r : J.Mark → ℝ}
    {n m : Type} [DecidableEq n] [Fintype n] {V : Coeff (H b) n}
    (A : Axes b o r)

open scoped Matrix.Norms.Operator in
private lemma raw_diff {z : ℂ} (s : J.Mark) (hv : V.Sound) (h : ‖Puiseux.q z‖ < r s) :
    ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ (fun w => (V.P (A.a s w)).val) w :=
  Complex.analyticAt_iff_eventually_differentiableAt.mp (hv.aux_fits.analyticAt (A.glass s h))

structure Extension (A : Axes b o r) (V : Coeff (H b) n) where
  N : Matrix n n ℂ
  nil : IsNilpotent N
  F : J.Mark → ℂ → GL n ℂ
  raw : ∀ s z, ‖Puiseux.q z‖ ≤ r s / 2 →
    (V.P (A.a s z)).val = wave N z * (F s (Puiseux.q z)).val
  hol : ∀ s w, ‖w‖ < r s / 2 → AnalyticAt ℂ (fun w => (F s w).val) w

lemma Extension.diff {A : Axes b o r} (E : Extension A V) (s : J.Mark) (w : ℂ)
    (h : ‖w‖ < r s / 2) : ∀ᶠ v in 𝓝 w, DifferentiableAt ℂ (fun v => (E.F s v).val) v :=
  Complex.analyticAt_iff_eventually_differentiableAt.mp (E.hol s w h)

theorem Axes.extend (good : V.Good) (M : J.Mark → Matrix m n ℂ)
    (R : ∀ s, Bank.ImageAt b (o.pt (J.loc s)) V (M s)) :
    ∃ E : Extension A V, ∀ s, ∃ Q : Matrix m n ℚ, Q.map η * (E.F s 0).val = M s := by
  obtain ⟨T,p⟩ := Uniform.common_turn A.cont A.pos V good A.a
    (fun s z hz => (A.lift s z hz).1) A.step
  let U := GeneralLinearGroup.map η T
  have h (s) := A.transported good s (R s) U (p s)
  have hv : V.Sound := ⟨good.P_eq,good.pol,good.fits⟩
  have part (s : J.Mark) :
      ∃ F : ℂ → GL n ℂ, (∃ Q : Matrix m n ℚ, Q.map η * (F 0).val = M s) ∧
      (∀ z, ‖Puiseux.q z‖ ≤ r s / 2 → (V.P (A.a s z)).val =
        wave (nilLog U) z * (F (Puiseux.q z)).val) ∧
      (∀ w, ‖w‖ < r s / 2 → AnalyticAt ℂ (fun w => (F w).val) w) := by
    obtain ⟨-,e,G,Q,hQ,l⟩ := h s
    have d := half_lt_self (A.pos s)
    obtain ⟨F,f,a,w⟩ := descend_limit (nilLog U) (P := fun z => V.P (A.a s z)) (r := r s / 2)
      (fun _ hz => Complex.analyticAt_iff_eventually_differentiableAt.mpr
        (raw_diff A s hv (hz.trans d)))
      (fun z hz => by rw [e];exact p s z (hz.trans_lt d)) G l
    exact ⟨F,⟨Q,by rw [f,hQ]⟩,a,w⟩
  choose F q a w using part
  exact ⟨⟨nilLog U,(h J.zero).1,F,a,w⟩,q⟩

end JSP1045.Prym.Disk
#print axioms JSP1045.Prym.Disk.Axes.extend
