import JSP1045.PrymFilUnit
import JSP1045.PrymGraphGlobal

/-! It suffices to know the rational limiting column on the generic
marks and the one nonzero arithmetic vector on the chosen base ray. -/
noncomputable section
set_option maxHeartbeats 460000
namespace JSP1045.Prym.TwoStep
open Matrix Function OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Groups
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent HodgeMetric
open Lattice.Chart LegendreFamily FlagGeneration.CurveDetection Cusp
open scoped Kronecker
local notation "K" => ℚ_[2]
local notation "η" => algebraMap ℚ ℂ
local notation "ρ" => algebraMap ℚ K
variable [Current] {S D U : Hall} {b : CurveInduction S} {o : Hom D b.Y.H}
    {g : Pass D S} {W : Coeff (H b) Ix}
    {n m : Type} [DecidableEq n] [Fintype n] [Fintype m] [DecidableEq m]
    {V : Coeff (H b) n} (R : Model b V)
    {A : D.Mark → Matrix m (n × Ix) ℂ}
    (G : Bank.Rows (b := b) o (R.pair W) A)
    (r : b.x.comp o = g.toHom) (Z : ClockRows b o G.zero W)
    {s : D.Mark}
    (v : MarkedRay (H b) (Bank.basicEdge b o G.zero) (D.loc s).toRingHom)

variable (j : Pass U D) (d : n → U.A)

variable (F : G.Frame) (gv : V.Good)
    (short : ∀ t, (F.fiber t).F 0 = ⊤ ∧ (F.fiber t).F 2 = ⊥)

include Z gv short in
theorem unit_generic
    (rat : ∀ t : U.Mark, Injective (U.eval t) → ∃ a : MarkedRay (H b) (Bank.basicEdge b o G.zero)
        (D.loc (j.lift t)).toRingHom, ∃ P x, MarkValue R G r a P x (U.eval t ∘ d))
    (a : MarkedRay (H b) (Bank.basicEdge b o G.zero) (D.loc (j.lift U.zero)).toRingHom)
    {P : Matrix n n ℚ} {x : n → ℚ} (h : MarkValue R G r a P x (U.eval U.zero ∘ d))
    (nz : x ≠ 0) (im : x ∈ P.mulVecLin.range)
    (ar : ∀ q : U.Route (U.loc U.zero) (U.loc U.zero),
      (V.tr _ _ (a.up a (j.sendLift U.zero U.zero q))).val *ᵥ (ρ ∘ x) = ρ ∘ x) :
    HasUnit (m := FI.of m) (F.panel.pull j) := by
  obtain ⟨u,hu,vz,wt,tr⟩ := weighted_vector R G r Z a F gv P h.1 h.2.1 x nz im
  refine rational_unit _ (F.panel_cont.comp j.lift.continuous) (fun t => short (j.lift t))
    (clockLift R G j d F) ?_ U.zero _ vz (fun q => tr _ (ar q)) wt
    (value_at R G r Z j d F gv a h hu)
  let X := F.panel.pull j
  let y := clockLift R G j d F
  let f := fun t => (X.P t).val *ᵥ (U.eval t ∘ y)
  have c : Continuous X.P := F.panel_cont.comp j.lift.continuous
  have cf : Continuous f := ((Units.continuous_iff.mp c).1).matrix_mulVec
    (continuous_pi fun i => (Sol.continuous_apply (y i)).comp U.loc.continuous)
  let g : (m → ℚ) → m → ℂ := fun z => η ∘ z
  have sub (t : U.Mark) (it : Injective (U.eval t)) : f t ∈ Set.range g := by
    obtain ⟨b',B,v,k⟩ := rat t it
    obtain ⟨w,e⟩ := (Z.img (j.lift t)).onto (Bank.basicArc r b') (Z.sur _) 1
    exact ⟨_,(value_at R G r Z j d F gv b' k e).symm⟩
  intro t
  exact ⟨_,(Graph.global_const cf (Set.countable_range g) sub t U.zero).trans
    (value_at R G r Z j d F gv a h hu)⟩
end JSP1045.Prym.TwoStep
#print axioms JSP1045.Prym.TwoStep.unit_generic
