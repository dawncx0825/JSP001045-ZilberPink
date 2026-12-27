module
public import JSP1045.PrymPull
public import JSP1045.PrymRealization
import JSP1045.ArithMovingCusp

/-! The principal open supplied by the degeneration may be chosen
after specifying the target panel, its maps, and a single weight test. -/
@[expose] public section
noncomputable section
namespace JSP1045.Prym

open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink FlagGeneration FlagRealization
open Period DegreeEstimates Jacobi Coefficients Tangent Jacobi.PeriodGeneration

attribute [local instance] Tangent.Edge.current

variable {S : Hall} {m k : FI} {Y : Panel 2 S m} {V : Panel 2 S k}

def MeasuredOnOpen (V : Panel 2 S k) : Prop :=
  ∃ (K : Hall) (g : Pass K S), g.Principal ∧
    ∀ (i : FI) (ρ : i → K.A), Algebra.adjoin K.E (Set.range ρ) = ⊤ →
      ∃ b : Box i (V.pull g), b.coord = ρ ∧ b.X.Good ∧
        MumfordTate.WeightCondition b.X.plusTate ∧ Native RealizableData b.X.plusTate

theorem Extract.of_open (a : Extract Y V) (w : Weight V)
    (hi : Complex.I ∈ S.E) (src : ∃ (K : Hall) (g : Pass K S), g.Principal ∧ Source (Y.pull g)) : MeasuredOnOpen V := by
  obtain ⟨K,g,h,run⟩ := src
  refine ⟨K,g,h,?_⟩
  intro i ρ gen
  obtain ⟨b,e,bg,bn⟩ := run i ρ gen
  obtain ⟨c,p,cg,cn⟩ := (a.pull g).apply b bg bn (g.le hi)
  exact ⟨c,p.trans e,cg,w.at_pull g c,cn⟩

open CurveDetection
attribute [local instance] HodgeMetric.Direct.rules

theorem Smoothing.measured [CurveCriterion] {b : CurveInduction S}
    {n r : Type} [DecidableEq n] [Fintype n] [DecidableEq r] [Fintype r]
    [Nonempty n] [Nonempty r] {L : Coeff b.star.U.H (n × r)}
    (h : Smoothing Y b L) (hi : Complex.I ∈ S.E) (fr : Framed Y)
    (a : Extract Y V) (w : Weight V) : MeasuredOnOpen V := by
  obtain ⟨d,_,K,g,op,_,run⟩ := h.native hi fr
  refine a.of_open w hi ⟨K,g,⟨d,op⟩,?_⟩
  intro i ρ gen
  obtain ⟨b,e,bg,bn,_⟩ := run i ρ gen
  exact ⟨b,e,bg,bn⟩

end JSP1045.Prym
#print axioms JSP1045.Prym.Extract.of_open
#print axioms JSP1045.Prym.Smoothing.measured
