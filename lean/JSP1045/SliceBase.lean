module
public import JSP1045.PrymSlice
import JSP1045.ArithMovingCusp

/-! Allow the curve and its degeneration to be chosen on a further
base. One weight test on the original system still suffices. -/
@[expose] public section
noncomputable section
namespace JSP1045.Prym
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink FlagGeneration FlagRealization CurveDetection
open Period DegreeEstimates Jacobi.PeriodGeneration Jacobi Coefficients
attribute [local instance] Tangent.Edge.current HodgeMetric.Direct.rules

variable {H K : Hall} {j k l m : FI}
    {Y : Panel 2 K m} {M : Panel 2 K l} {V : Panel 2 H k}

theorem prepare_on_cover (u : Pass K H) (v : Box j V) (vg : v.X.Good)
    (a : Extract Y M) (p : (V.dual.pull u).Map M) (mono : p.Mono) :
    Prepared (V.dual.pull u) := by
  let c := dual_box v
  have g : c.X.Good := vg.tensorSystem TensorExpr.x.dual
  exact ⟨g.sound.pull u,moderate_sub p mono a.target.moderate,fun _ _ _ => g.four _ _ _,
    ⟨c.weight, fun _ => g.W _⟩,⟨c.grade,fun _ => g.F _⟩⟩

theorem Smoothing.cover [CurveCriterion] {b : CurveInduction K}
    {n r : Type} [DecidableEq n] [Fintype n] [DecidableEq r] [Fintype r]
    [Nonempty n] [Nonempty r] {L : Coeff b.star.U.H (n × r)}
    (h : Smoothing Y b L) (hi : Complex.I ∈ H.E) (fr : Framed Y)
    (a : Extract Y M) (v : Box j V) (vg : v.X.Good)
    (u : Pass K H) (p : (V.dual.pull u).Map M) (mono : p.Mono)
    (w : MumfordTate.WeightCondition v.X.plusTate) : MeasuredOnOpen (V.pull u) := by
  have prep := prepare_on_cover u v vg a p mono
  obtain ⟨d,_,J,g,op,_,run⟩ := h.native (u.le hi) fr
  refine ⟨J,g,⟨d,op⟩,?_⟩
  intro i ρ gen
  obtain ⟨c,e,cg,cn,_⟩ := run i ρ gen
  have result := (a.pull g).slice c cg cn (g.le (u.le hi)) (prep.pull g) (p.pull g) mono
  rw [Panel.pull_dual,Panel.pull_dual,bidual] at result
  obtain ⟨z,eq,zg,zn⟩ := result
  have weight : Weight V := ⟨_,v,w⟩
  refine ⟨z,eq.trans e,zg,?_,zn⟩
  have all : ∀ c : Box i (V.pull (u.comp g)), MumfordTate.WeightCondition c.X.plusTate :=
    weight.at_pull (u.comp g)
  rw [Panel.pull_comp] at all
  exact all z

end JSP1045.Prym
#print axioms JSP1045.Prym.Smoothing.cover
