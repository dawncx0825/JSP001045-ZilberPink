import JSP1045.PrymDivClockLoop
import JSP1045.PrymDivClockMark

/-! Rational change of betti marking for two radial rays of the
same radius. A single matrix compares every positive point. -/
noncomputable section
namespace JSP1045.Prym.Cusp.ClockMap
open Matrix Filter _root_.Topology OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Tangent Transport Coefficients LegendreFamily
open FlagGeneration.CurveDetection
open scoped unitInterval Matrix.Norms.Operator
local notation "tail" => 𝓝[>] (0:I)
local notation "η" => algebraMap ℚ ℂ
local notation "ρ" => algebraMap ℚ ℚ_[2]
variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {S D U : Hall} {e : Edge S.A U.A} {v : Edge D.A U.A}
    {x : S.Pt} {y : D.Pt} {p : Pass U (LegendreFamily.line E).H}

private lemma unchanged {H : Hall} {s t : I → H.Mark} (Y : ArithmeticSystem 2 H Ix)
    (cs : ContinuousOn s (Set.Ioi 0)) (ct : ContinuousOn t (Set.Ioi 0))
    (l : ∀ i, 0 < i → H.loc (s i) = H.loc (t i)) {i : I} (hi : 0 < i) :
    Y.shift _ _ (l i hi) = Y.shift _ _ (l 1 zero_lt_one) := by
  let A := Set.Ioi (0:I)
  have : LocallyPathConnectedSpace I := (convex_Icc (𝕜 := ℝ) (0 : ℝ) 1).locallyPathConnectedSpace
  have connected : IsConnected A := by
    have eq : A = Set.Ioc (0:I) 1 := Set.ext fun _ =>
      ⟨fun h => ⟨h,unitInterval.le_one'⟩,fun h => h.1⟩
    rw [eq]
    exact isConnected_Ioc zero_lt_one
  have : PathConnectedSpace A := isPathConnected_iff_pathConnectedSpace.mp
    (isOpen_Ioi.isConnected_iff_isPathConnected.mp connected)
  let f : C(A,H.Mark) := ⟨_,cs.domRestrict⟩
  let g : C(A,H.Mark) := ⟨_,ct.domRestrict⟩
  exact Y.shift_eq f g (fun k => l k.val k.prop) ⟨i,hi⟩ ⟨1,show (0:I) < 1 from zero_lt_one⟩

variable (A : ClockMap e p) (a : MarkedRay U e x.toRingHom)
    (B : ClockMap v p) (d : MarkedRay U v y.toRingHom)

lemma same_loc (h : A.ray a = B.ray d) (i : I) (hi : 0 < i) :
    (LegendreFamily.line E).H.loc (p.lift (d.lift i)) = (LegendreFamily.line E).H.loc (p.lift (a.lift i)) := by
  apply loc_of_eq
  have eq := congrArg (fun c : Ray (standard E).A => c.point i (standard E).edge.t) h
  change a.ray.point i (A.sq.ambient (standard E).edge.t) =
    d.ray.point i (B.sq.ambient (standard E).edge.t) at eq
  rw [A.time,B.time,a.loc _ hi,d.loc _ hi,RingHom.comp_apply,RingHom.comp_apply] at eq
  have u : p.ψ ((LegendreFamily.line E).X ()) = e.loc e.t := by
    rw [← A.op,RingHom.comp_apply,toLine_X,← (standard E).loc_X]
    exact (RingHom.congr_fun A.sq.onOpen (standard E).edge.t).trans (congrArg e.loc A.time)
  have w : p.ψ ((LegendreFamily.line E).X ()) = v.loc v.t := by
    rw [← B.op,RingHom.comp_apply,toLine_X,← (standard E).loc_X]
    exact (RingHom.congr_fun B.sq.onOpen (standard E).edge.t).trans (congrArg v.loc B.time)
  unfold coord
  rw [← u,← w] at eq
  rw [p.eval_lift,p.eval_lift,RingHom.comp_apply,RingHom.comp_apply]
  exact eq.symm

lemma shift_period (h : A.ray a = B.ray d) {W : Coeff (LegendreFamily.line E).H Ix} (good : W.Good)
    (l : (LegendreFamily.line E).H.loc (p.lift (d.lift 1)) = (LegendreFamily.line E).H.loc (p.lift (a.lift 1)))
    (i : I) (hi : 0 < i) :
    ((W.pull p).P (a.lift i)).val =
      (W.shift _ _ l).val.map η * ((W.pull p).P (d.lift i)).val := by
  have z := A.same_loc a B d h
  have eq := unchanged (s := p.lift ∘ d.lift) (t := p.lift ∘ a.lift) W.toArithmeticSystem
    (p.lift.continuous.comp_continuousOn d.cont) (p.lift.continuous.comp_continuousOn a.cont) z hi
  simp only [Function.comp_apply] at eq
  rw [Coeff.pull_P,Coeff.pull_P,good.P_eq _ _ (z i hi),eq,Units.val_mul]
  rfl

end JSP1045.Prym.Cusp.ClockMap
#print axioms JSP1045.Prym.Cusp.ClockMap.shift_period
