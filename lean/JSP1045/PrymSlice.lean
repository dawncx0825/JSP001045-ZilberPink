module
public import JSP1045.PrymBoundary
import JSP1045.ArithMovingCusp
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.SystemMaps

/-! Pullback from the marked group to a marked affine curve is injective.
Retain that direction. The subquotient of the degeneration need only
surject onto relative curve cohomology. -/
@[expose] public section
noncomputable section
namespace JSP1045.Prym

open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink FlagGeneration FlagRealization CurveDetection
open Period DegreeEstimates Jacobi.PeriodGeneration Jacobi Coefficients
attribute [local instance] Tangent.Edge.current HodgeMetric.Direct.rules

variable {H : Hall} {i j k l m : FI}
    {Y : Panel 2 H m} {M : Panel 2 H l} {V : Panel 2 H k}

set_option maxHeartbeats 650000 in
theorem Extract.slice (a : Extract Y M) (b : Box i Y) (good : b.X.Good)
    (real : Native RealizableData b.X) (hi : Complex.I ∈ H.E)
    (v : Prepared V) (p : V.Map M) (mono : p.Mono) :
    ∃ c : Box i V.dual, c.coord = b.coord ∧ c.X.Good ∧ Native RealizableData c.X.plusTate := by
  obtain ⟨n,Q,middle,e,f,h,inj,sur⟩ := a.cut
  obtain ⟨t,u,mt⟩ := a.tate
  obtain ⟨w,d,ω,k₁,A⟩ := a.target.shared b.coord b.c good.adjoin
  obtain ⟨w',d',ω',k₂,B⟩ := middle.shared b.coord b.c good.adjoin
  obtain ⟨w₀,d₀,ω₀,k₀,C⟩ := v.shared b.coord b.c good.adjoin
  let c := pack M b.coord b.c w d ω k₁
  let X : SystemData := ⟨i,c.X⟩
  let P : Companion X := ⟨_,Y,b.weight,b.grade,b.ω,b.bud⟩
  let R : Companion X := ⟨n,Q,w',d',ω',k₂⟩
  have r := native_subquotient (P.expr e) R A (good.tensorSystem e) B
    f inj h sur (native_tensor e real)
  let c₀ := pack V b.coord b.c w₀ d₀ ω₀ k₀
  let X₀ : SystemData := ⟨i,c₀.X⟩
  let D : Companion X₀ := ⟨l,M,w,d,ω,k₁⟩
  have r₀ := native_subquotient D (primary X₀) C A C p mono (.id _) Panel.Map.epi_id r
  exact ⟨dual_box c₀,rfl,C.tensorSystem TensorExpr.x.dual,
    native_plus (native_tensor TensorExpr.x.dual r₀) (extract_tate b good real hi t u mt)⟩

theorem Smoothing.slice [CurveCriterion] {b : CurveInduction H}
    {n r : Type} [DecidableEq n] [Fintype n] [DecidableEq r] [Fintype r]
    [Nonempty n] [Nonempty r] {L : Coeff b.star.U.H (n × r)}
    (h : Smoothing Y b L) (hi : Complex.I ∈ H.E) (fr : Framed Y)
    (a : Extract Y M) (v : Box j V) (vg : v.X.Good)
    (p : V.dual.Map M) (mono : p.Mono)
    (w : MumfordTate.WeightCondition v.X.plusTate) : MeasuredOnOpen V := by
  have prep := prepared_of_box (dual_box v) (vg.tensorSystem TensorExpr.x.dual)
    (moderate_sub p mono a.target.moderate)
  obtain ⟨d,_,K,g,op,_,run⟩ := h.native hi fr
  refine ⟨K,g,⟨d,op⟩,?_⟩
  intro i ρ gen
  obtain ⟨c,e,cg,cn,_⟩ := run i ρ gen
  have result := (a.pull g).slice c cg cn (g.le hi) (prep.pull g) (p.pull g) mono
  rw [Panel.pull_dual,bidual] at result
  obtain ⟨z,rfl',zg,zn⟩ := result
  have weight : Weight V := ⟨_,v,w⟩
  exact ⟨z,rfl'.trans e,zg,weight.at_pull g z,zn⟩

end JSP1045.Prym
#print axioms JSP1045.Prym.Smoothing.slice
