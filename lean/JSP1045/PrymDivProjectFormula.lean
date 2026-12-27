import JSP1045.PrymDivProjection

/-! With the full cohomology basis fixed, there is a single regular
coordinate map to the smoothed anti-invariant period matrix. -/
noncomputable section
set_option maxHeartbeats 175000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Matrix Function Module
open OAI.NumberTheory.Transcendence Cell PeriodBounds GeometricFamilies MarkedSystems Geo
open OAI.AlgebraicGeometry.ZilberPink Coefficients

variable {H K : Hall} {n k : ℕ} {R : Panel 2 H (Fin n)}
    {Q : Panel 2 H (Fin k)} {f : Pass K H} {V : Coeff K (Fin k)}
local notation "η" => algebraMap ℚ ℂ

theorem change_frame (e : Polar.Realizes (Q.pull f) V) (p : R.Map Q) :
    ∃ D : Matrix (Fin k) (Fin n) K.A, ∀ s : K.Mark,
      (V.P s).val * D.map (K.eval s) = p.β.map η * (R.P (f.lift s)).val := by
  obtain ⟨g,hg⟩ := e.formula
  refine ⟨(g⁻¹).val * (p.pull f).dR,fun s => ?_⟩
  rw [hg,Units.val_mul,Matrix.map_mul,Matrix.mul_assoc,← Matrix.mul_assoc
    (GeneralLinearGroup.map (K.eval s) g).val]
  have h : (GeneralLinearGroup.map (K.eval s) g).val * (g⁻¹).val.map (K.eval s) = 1 := by
    change g.val.map (K.eval s) * _ = _
    rw [← Matrix.map_mul,Units.mul_inv,Matrix.map_one] <;> simp
  rw [h,Matrix.one_mul]
  exact (p.pull f).comm s

theorem project_formula (e : Polar.Realizes (Q.pull f) V)
    {Y : SchFT H.A} {j : Y ⟶ Y} (sq : j ≫ j = 𝟙 Y)
    (τ : R.Map R) (a : Q.Map R) (i : a.Mono)
    (h : (Matrix.toLin' a.β).range = (Matrix.toLin' (τ.β + 1)).ker)
    {x : (Sp H.A).pt ℂ} (b : Basis (Fin n) ℚ ((single Y).HB x ℚ 1))
    (t : Expresses τ.β (pullB x ℚ 1 (singleMap j) ∘ b) b) :
    ∃ D : Matrix (Fin k) (Fin n) K.A, ∀ s : K.Mark,
      a.β.map η * ((V.P s).val * D.map (K.eval s)) =
        (1 - τ.β).map η * (R.P (f.lift s)).val := by
  obtain ⟨p,hp,_⟩ := deck_projection sq τ a i h b t
  obtain ⟨D,hd⟩ := change_frame e p
  exact ⟨D,fun s => by rw [hd,← Matrix.mul_assoc,← Matrix.map_mul,hp]⟩

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.project_formula
