import JSP1045.FrameRemainder

/-! Expand the connection in finitely many algebraic functions, so its
first-order effect can be measured using only affine coordinates. -/
noncomputable section
namespace JSP1045.PanelGrowth

open Set _root_.Topology Filter Matrix KaehlerDifferential
open OAI.NumberTheory.Transcendence Geo
open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Jacobi.GrowthData AG

variable {H : Hall} {n : Type} [Fintype n] [DecidableEq n] {X : Panel 2 H n}

def linearStep (X : Panel 2 H n) (b : n → n → H.A →₀ H.A) (s t : H.Mark) (i j : n) :=
  ∑ k, (X.P s).val i k * ∑ a ∈ (b k j).support, H.eval s (b k j a) * H.eval t a

open scoped Matrix.Norms.Operator in
theorem frame_linear (hv : X.Sound) :
    ∃ b : n → n → H.A →₀ H.A, ∀ s : H.Mark, ∀ i j, ∃ U ∈ 𝓝 s, ∀ a ∈ U, ∀ c ∈ U,
      ‖((X.P c).val i j - linearStep X b s c i j) -
        ((X.P a).val i j - linearStep X b s a i j)‖ ≤ ‖bar H (H.loc c) - bar H (H.loc a)‖ := by
  have h (i j) : X.conn i j ∈ Submodule.span H.A (range (D ℚ H.A)) := by
    rw [span_range_derivation]; trivial
  choose b hb using fun i j => Finsupp.mem_span_range_iff_exists_finsupp.mp (h i j)
  refine ⟨b,fun s i j => remainder s (fun t => (X.P t).val i j - linearStep X b s t i j) ?_ ?_⟩
  · intro g z hg _
    exact ((hv.analyticAt hg).op_apply i j).fun_sub
      (Finset.analyticAt_fun_sum _ fun k _ => analyticAt_const.fun_mul
        (Finset.analyticAt_fun_sum _ fun a _ => analyticAt_const.fun_mul (hg.hol a)))
  intro g e
  subst s
  have d : HasDerivAt (fun z => linearStep X b (g.pt 0) (g.pt z) i j)
      (((X.P (g.pt 0)).val * X.conn.map g.hit) i j) 0 := by
    rw [Matrix.mul_apply]
    refine HasDerivAt.fun_sum fun k _ => HasDerivAt.const_mul _ ?_
    rw [Matrix.map_apply, ← hb k j]
    simp only [Finsupp.sum, map_sum, LinearMap.map_smulₛₗ,smul_eq_mul]
    exact HasDerivAt.fun_sum fun a _ => (g.der a).const_mul _
  have de := (hv.conn g i j).sub d
  rw [sub_self] at de
  exact de

end JSP1045.PanelGrowth
#print axioms JSP1045.PanelGrowth.frame_linear
