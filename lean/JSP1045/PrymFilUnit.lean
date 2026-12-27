import JSP1045.PrymFilTop
import JSP1045.PrymFilVector
import JSP1045.PrymFilBase
import JSP1045.PrymSectionContinuous

/-! Recover an ordinary unit from a common algebraic column whose
marked Prym limits are rational and invariant under local inertia.
Arithmetic and nonvanishing are needed only at the base mark. -/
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

def MarkValue (P : Matrix n n ℚ) (x : n → ℚ) (y : n → ℂ) : Prop :=
  P * P = 0 ∧ (V.tr _ _ v.inertia).val = 1 + P.map ρ ∧ P *ᵥ x = 0 ∧
    ∃ (N : Matrix n n ℂ) (C : GL n ℂ), IsNilpotent N ∧
      ∃ lim : FaceLimit b (o.pt (D.loc s)) R.localCoeff.P N C,
        (lim.marked (Bank.basicArc r v).approach).val *ᵥ y = η ∘ x

def clockLift (F : G.Frame) : m → U.A :=
  F.dR.map j.ψ *ᵥ vecTensor d (Pi.single 0 1 : Ix → U.A)

theorem clockLift_period (F : G.Frame) (t : U.Mark) :
    ((F.panel.pull j).P t).val *ᵥ (U.eval t ∘ clockLift R G j d F) =
      A (j.lift t) *ᵥ vecTensor (U.eval t ∘ d) (Pi.single 0 1) := by
  let y := vecTensor d (Pi.single 0 1 : Ix → U.A)
  have e : U.eval t ∘ clockLift R G j d F =
      F.dR.map (D.eval (j.lift t)) *ᵥ vecTensor (U.eval t ∘ d) (Pi.single 0 1) := by
    have p : U.eval t ∘ y = vecTensor (U.eval t ∘ d) (Pi.single 0 1) := by
      funext i
      by_cases h : i.2 = 0 <;> simp [y,vecTensor_apply,Pi.single_apply,h]
    have c : U.eval t ∘ clockLift R G j d F =
        (F.dR.map j.ψ).map (U.eval t) *ᵥ (U.eval t ∘ y) :=
      funext ((U.eval t).map_mulVec (F.dR.map j.ψ) y)
    rw [c,p,j.eval_matrix]
  rw [Panel.pull_P,e,mulVec_mulVec,F.period]

variable (F : G.Frame) (gv : V.Good)
    (short : ∀ t, (F.fiber t).F 0 = ⊤ ∧ (F.fiber t).F 2 = ⊥)

include gv in
theorem value_at {t : U.Mark}
    (a : MarkedRay (H b) (Bank.basicEdge b o G.zero) (D.loc (j.lift t)).toRingHom)
    {P : Matrix n n ℚ} {x : n → ℚ} (h : MarkValue R G r a P x (U.eval t ∘ d))
    {u : Ix → ℚ} (hu : (Z.img (j.lift t)).row (Bank.basicArc r a) *ᵥ u = 1) :
    ((F.panel.pull j).P t).val *ᵥ (U.eval t ∘ clockLift R G j d F) =
      η ∘ (((G.img (j.lift t)).row (Bank.basicArc r a) * Cusp.column n u) *ᵥ x) := by
  obtain ⟨sq,p,hx,N,C,nil,lim,e⟩ := h
  rw [clockLift_period]
  refine Z.lift_fixed (Bank.basicArc r a) R (G.img (j.lift t)) gv (G.ker _) P sq ?_ ?_
    u hu nil lim x hx _ e
  · rw [Bank.basic_inertia];exact p
  rw [Bank.basic_inertia];exact trivial_chi a

include Z gv short in
theorem unit_of_values
    (rat : ∀ t : U.Mark, ∃ a : MarkedRay (H b) (Bank.basicEdge b o G.zero)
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
  intro t
  obtain ⟨b',B,y,k⟩ := rat t
  obtain ⟨w,e⟩ := (Z.img (j.lift t)).onto (Bank.basicArc r b') (Z.sur _) 1
  exact ⟨_,value_at R G r Z j d F gv b' k e⟩
end JSP1045.Prym.TwoStep
#print axioms JSP1045.Prym.TwoStep.unit_of_values
