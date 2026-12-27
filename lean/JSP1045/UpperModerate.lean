import JSP1045.UpperControl
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.ComparisonDerivative

/-! The inverse-growth condition is redundant for integral panels.
Squaring the determinant removes the finite sign monodromy. -/
noncomputable section
namespace JSP1045.PanelGrowth

open _root_.Topology Filter Set Matrix
open OAI.NumberTheory.Transcendence Geo
open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink.Coefficients

variable {H : Hall} {n : Type} [DecidableEq n] [Fintype n] {p : ℕ} [Fact p.Prime]
    {V : Panel p H n}

theorem det_descends (hi : V.BettiIntegral) :
    ∃ F : H.Pt → ℂ, ∀ x, F (H.loc x) = (V.P x).val.det ^ 2 := by
  choose w hw using H.surjective
  refine ⟨fun y => (V.P (w y)).val.det ^ 2,fun x => ?_⟩
  let t := w (H.loc x)
  have e : H.loc x = H.loc t := (hw _).symm
  obtain ⟨a,ha⟩ := hi _ _ e
  change (V.P t).val.det ^ 2 = _
  rw [V.P_eq x t e, ← ha,Units.val_mul,Matrix.det_mul,mul_pow]
  have ea : a.val.det ^ 2 = 1 := by
    rcases Int.isUnit_iff.mp ((Matrix.isUnit_iff_isUnit_det _).mp a.isUnit) with u|u <;>
      rw [u] <;> norm_num
  change ((a.val.map (algebraMap ℤ ℚ)).map (algebraMap ℚ ℂ)).det ^ 2 * _ = _
  have w : (algebraMap ℚ ℂ) ((algebraMap ℤ ℚ) a.val.det) =
      ((a.val.map (algebraMap ℤ ℚ)).map (algebraMap ℚ ℂ)).det :=
    (congrArg _ ((algebraMap ℤ ℚ).map_det a.val)).trans
      ((algebraMap ℚ ℂ).map_det (a.val.map (algebraMap ℤ ℚ)))
  rw [← w,← map_pow,← map_pow,ea,map_one,map_one,one_mul]

theorem det_hol (hv : V.Sound) {F : H.Pt → ℂ}
    (eq : ∀ x, F (H.loc x) = (V.P x).val.det ^ 2) :
    Continuous F ∧ AffineUnit.AlongArcs F := by
  constructor
  · apply (H.covering.isLocalHomeomorph.isOpenMap.isQuotientMap H.loc.continuous
      H.surjective).continuous_iff.mpr
    rw [show (F ∘ H.loc) = (fun x => (V.P x).val.det ^ 2) from funext eq]
    have c := hv.cont
    fun_prop
  intro x z _ hx
  obtain ⟨s,hs⟩ := H.surjective (x z)
  obtain ⟨g,hg,_,eg⟩ := Glass.exists_lift x z hx s hs
  have d (i j : n) : DifferentiableAt ℂ (fun y => (V.P (g y)).val i j) z := by
    have hv' := (hv.conn (hg.slice 1) i j).differentiableAt
    have e : DifferentiableAt ℂ (fun y => (V.P (g (z+y))).val i j) 0 := by
      simpa only [Glass.slice, smul_eq_mul, mul_one] using hv'
    have u : DifferentiableAt ℂ (fun y => (V.P (g (z+y))).val i j) (z-z) := by
      rw [sub_self]; exact e
    simpa [Function.comp_def] using u.comp (f := fun y => y-z) z (show DifferentiableAt ℂ (fun y => y-z) z by fun_prop)
  have hd : DifferentiableAt ℂ (fun y => (V.P (g y)).val.det) z := by
    simp only [Matrix.det_apply']
    apply DifferentiableAt.fun_sum
    intro τ _
    exact (differentiableAt_const _).mul (DifferentiableAt.fun_finsetProd
      (fun i _ => d (τ i) i))
  refine (hd.pow 2).congr_of_eventuallyEq ?_
  exact eg.mono fun t e => (congrArg F e.symm).trans (eq (g t))

theorem Upper.moderate (hv : V.Sound) (hi : V.BettiIntegral) (h : Upper V.P) :
    Moderate V.P := by
  obtain ⟨F,eq⟩ := det_descends hi
  obtain ⟨c,hol⟩ := det_hol hv eq
  have nz (y) : F y ≠ 0 := by
    obtain ⟨x,rfl⟩ := H.surjective y
    rw [eq]
    exact pow_ne_zero 2 ((Matrix.isUnit_iff_isUnit_det _).mp (V.P x).isUnit).ne_zero
  intro S _ _ _ x cx sa b hb
  refine pair (h x cx sa b hb) (Growth.Bound.of_sq ?_)
  have hinv := AffineUnit.inverse c nz hol (h.control eq) b (H.loc ∘ x) hb
  exact hinv.congr fun t => by rw [Function.comp_apply,Function.comp_apply,eq,inv_pow]; rfl

end JSP1045.PanelGrowth
#print axioms JSP1045.PanelGrowth.Upper.moderate
