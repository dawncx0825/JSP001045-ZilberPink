import JSP1045.PrymDivClockDyn

/-! Retain the clock vector used in the arithmetic action, so that the same rational basis can be used for the Hodge comparison. -/
noncomputable section
set_option maxHeartbeats 440000
namespace JSP1045.Prym.Cusp
open Matrix Function OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Groups
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent HodgeMetric
open Lattice.Chart LegendreFamily FlagGeneration.CurveDetection
local notation "K" => ℚ_[2]
local notation "η" => algebraMap ℚ ℂ
local notation "ρ" => algebraMap ℚ ℚ_[2]
variable [Current] {S D : Hall} {b : CurveInduction S} {o : Hom D b.Y.H}
    {g : Pass D S} {z : o.ψ b.t = 0} (r : b.x.comp o = g.toHom)
    {W : Coeff (H b) Ix} (Z : ClockRows b o z W)
    {s : D.Mark} (v : MarkedRay (H b) (Bank.basicEdge b o z) (D.loc s).toRingHom)
    {n m : Type} [DecidableEq n] [Fintype n] [Fintype m]
    {V : Coeff (H b) n} (R : Model b V)
    {A : Matrix m (n × Ix) ℂ} (h : Bank.ImageAt b (o.pt (D.loc s)) (R.pair W) A)

private lemma chart_transport (x y) (p : (H b).Route ((H b).loc x) ((H b).loc y)) :
    ((V.tensor (W.pull (Pass.id _))).plus.tr x y p) = (R.pair W).tr x y p := by
  rw [Coeff.plus_tr]
  change scalarPadic _ _ * glTens (V.tr x y p,
    (W.toArithmeticSystem.pull (Pass.id _)).tr x y p) = _
  rw [ArithmeticSystem.pull_id]
  rfl

include Z in
theorem ClockRows.column_lift (good : V.Good) (ep : Surjective h.β.mulVec)
    (ker : (h.β.map η).mulVecLin.ker = h.N.mulVecLin.range)
    (sq : logMat V v * logMat V v = 0) :
    let P := (h.row (Bank.basicArc r v)).map ρ
    ∃ u : Ix → ℚ, (Z.img s).row (Bank.basicArc r v) *ᵥ u = 1 ∧
      let L := h.row (Bank.basicArc r v) * column n u
      Bijective L.mulVec ∧
      ∀ (q : D.Route (D.loc s) (D.loc s)) (T : Matrix m m K),
        T * P = P * ((R.pair W).tr _ _
          ((Bank.basicArc r v).up (Bank.basicArc r v) q)).val →
        ∃ a : K, ∀ x : n → K, let y := (V.tr _ _ (v.up v q)).val *ᵥ x;
          T *ᵥ (L.map ρ *ᵥ x) = L.map ρ *ᵥ (y + a • ((logMat V v) *ᵥ y)) := by
  let Q := h.row (Bank.basicArc r v)
  have kh : (Q.map ρ).mulVecLin.ker =
      (logMat (V.tensor (W.pull (Bank.basic z r).f)).plus v).mulVecLin.range := by
    have k := h.inertia_range (R.pair_equiv W good Z.good) ker (Bank.basicArc r v)
    rw [Bank.basic_inertia] at k
    change _ = (((V.tensor (W.pull (Pass.id _))).plus.tr _ _ v.inertia)⁻¹.val - 1).mulVecLin.range
    rw [chart_transport R]
    exact k
  obtain ⟨u,hu,bi,act⟩ := Z.rational_lift (Bank.basic z r) v V Q kh sq
    (h.onto (Bank.basicArc r v) ep)
  refine ⟨u,hu,bi,fun q T ht => act q T ?_⟩
  rw [Bank.basic_up] at ht
  change T * Q.map ρ = Q.map ρ * ((V.tensor (W.pull (Pass.id _))).plus.tr _ _ (v.up v q)).val
  rw [chart_transport R]
  exact ht

variable [DecidableEq m] {P : D.Mark → Matrix m (n × Ix) ℂ} (Y : Bank.Rows (b := b) o (R.pair W) P)

include r Z in
theorem ClockRows.column_dynamics (good : V.Good)
    (sq : logMat V v * logMat V v = 0) :
    ∃ u : Ix → ℚ, (Z.img s).row (Bank.basicArc r v) *ᵥ u = 1 ∧
      let L := (Y.img s).row (Bank.basicArc r v) * column n u
      Bijective L.mulVec ∧
      ∀ (q : D.Route (D.loc s) (D.loc s)),
        ∃ a : K, ∀ x : n → K, let y := (V.tr _ _ (v.up v q)).val *ᵥ x;
          (Y.tr s s q).val *ᵥ (L.map ρ *ᵥ x) =
            L.map ρ *ᵥ (y + a • ((logMat V v) *ᵥ y)) := by
  obtain ⟨u,hu,h,t⟩ := Z.column_lift r v R (Y.img s) good (Y.onto s) (Y.ker s) sq
  exact ⟨u,hu,h,fun q => t q _ (Y.rel (s := s) (t := s) (Bank.basicArc r v) (Bank.basicArc r v) q)⟩

end JSP1045.Prym.Cusp
#print axioms JSP1045.Prym.Cusp.ClockRows.column_dynamics
