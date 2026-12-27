import JSP1045.PrymDivClockAxis
import JSP1045.PrymSectionSystem

/-! Transport of the graph of specialization in any rational presentation
of the full coupled cokernel. Invariance under shears is used only for
vectors already belonging to the graph. -/
noncomputable section
set_option maxHeartbeats 440000
namespace JSP1045.Prym.Cusp
open Matrix Function OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Groups
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent HodgeMetric
open Lattice.Chart LegendreFamily FlagGeneration.CurveDetection
local notation "K" => ℚ_[2]
local notation "ρ" => algebraMap ℚ ℚ_[2]
variable [Current] {S D : Hall} {b : CurveInduction S} {o : Hom D b.Y.H}
    {g : Pass D S} {z : o.ψ b.t = 0} (r : b.x.comp o = g.toHom)
    {W : Coeff (H b) Ix} (Z : ClockRows b o z W)
    {s : D.Mark} (v : MarkedRay (H b) (Bank.basicEdge b o z) (D.loc s).toRingHom)
    {n m : Type} [DecidableEq n] [Fintype n] [Fintype m] [DecidableEq m]
    {V : Coeff (H b) n} (R : Model b V)
    {A : D.Mark → Matrix m (n × Ix) ℂ} (Y : Bank.Rows (b := b) o (R.pair W) A)

include r Z in
theorem ClockRows.dynamics (good : V.Good)
    (sq : logMat V v * logMat V v = 0) :
    ∃ L : Matrix m n ℚ, Bijective L.mulVec ∧
      ∀ (q : D.Route (D.loc s) (D.loc s)),
        ∃ a : K, ∀ x : n → K, let y := (V.tr _ _ (v.up v q)).val *ᵥ x;
          (Y.tr s s q).val *ᵥ (L.map ρ *ᵥ x) =
            L.map ρ *ᵥ (y + a • ((logMat V v) *ᵥ y)) := by
  obtain ⟨L,h,t⟩ := Z.axis_lift r v R (Y.img s) good (Y.onto s) (Y.ker s) sq
  exact ⟨L,h,fun q => t q _ (Y.rel (s := s) (t := s) (Bank.basicArc r v) (Bank.basicArc r v) q)⟩

variable (L : Matrix m n ℚ) (q : D.Route (D.loc s) (D.loc s))
    (act : ∃ a : K, ∀ x : n → K, let y := (V.tr _ _ (v.up v q)).val *ᵥ x;
        (Y.tr s s q).val *ᵥ (L.map ρ *ᵥ x) =
          L.map ρ *ᵥ (y + a • ((logMat V v) *ᵥ y)))

include act in
theorem graph_move {X : Type} (G : (n → K) → X → Prop) (T : X → X)
    (shear : ∀ x y, G x y → ∀ a : K, G (x + a • ((logMat V v) *ᵥ x)) y)
    (ar : ∀ x y, G x y → G ((V.tr _ _ (v.up v q)).val *ᵥ x) (T y))
    {u : m → K} {y : X} (h : ∃ x, L.map ρ *ᵥ x = u ∧ G x y) :
    ∃ x, L.map ρ *ᵥ x = (Y.tr s s q).val *ᵥ u ∧ G x (T y) := by
  obtain ⟨a,t⟩ := act
  obtain ⟨x,rfl,hx⟩ := h
  exact ⟨_,(t x).symm,shear _ _ (ar x y hx) a⟩

include act in
theorem edge_move (x : n → K) (zero : logMat V v *ᵥ x = 0)
    (ar : (V.tr _ _ (v.up v q)).val *ᵥ x = x) :
    (Y.tr s s q).val *ᵥ (L.map ρ *ᵥ x) = L.map ρ *ᵥ x := by
  obtain ⟨a,t⟩ := act
  simpa only [ar,zero,smul_zero,add_zero] using t x

end JSP1045.Prym.Cusp
#print axioms JSP1045.Prym.Cusp.ClockRows.dynamics
#print axioms JSP1045.Prym.Cusp.graph_move
#print axioms JSP1045.Prym.Cusp.edge_move
