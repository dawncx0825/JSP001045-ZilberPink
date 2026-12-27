/-
SPDX-License-Identifier: Apache-2.0
The bidual calculation follows the HodgeSystem.dual_twice proof from
OpenAI/math (OpenAI and contributors).
https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/MarkedSystems/Polarizations/PolarizationOperations.lean
Changes for JSP1045. Include the de Rham comparison and allow duality
after taking the subquotient. No polarization input is needed.
-/
module

public import JSP1045.PrymTransport
import JSP1045.ArithMovingCusp

@[expose] public section
noncomputable section
namespace JSP1045.Prym
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink FlagGeneration FlagRealization CurveDetection
open Period DegreeEstimates Jacobi.PeriodGeneration Jacobi Coefficients

variable {H : Hall} {i m k : FI} {Y : Panel 2 H m} {V : Panel 2 H k}

lemma bidual (V : Panel 2 H k) : V.dual.dual = V := by
  refine Panel.ext (HodgeSystem.ext (ArithmeticSystem.ext ?_ ?_) ?_) ?_
  · funext x y r; simp
  · funext x y e; simp
  · funext x; exact MHS.dual_dual (V.fiber x)
  · funext x; simp

attribute [local instance] Tangent.Edge.current HodgeMetric.Direct.rules

set_option maxHeartbeats 400000 in
theorem Extract.dual (a : Extract Y V) (b : Box i Y) (good : b.X.Good)
    (real : Native RealizableData b.X) (hi : Complex.I ∈ H.E) :
    ∃ c : Box i V.dual, c.coord = b.coord ∧ c.X.Good ∧ Native RealizableData c.X.plusTate := by
  obtain ⟨n,Q,middle,e,f,h,inj,sur⟩ := a.cut
  obtain ⟨t,u,m⟩ := a.tate
  obtain ⟨w,d,ω,l,A⟩ := a.target.shared b.coord b.c good.adjoin
  obtain ⟨w',d',ω',l',B⟩ := middle.shared b.coord b.c good.adjoin
  let c := pack V b.coord b.c w d ω l
  let X : SystemData := ⟨i,c.X⟩
  let P : Companion X := ⟨_,Y,b.weight,b.grade,b.ω,b.bud⟩
  let R : Companion X := ⟨n,Q,w',d',ω',l'⟩
  have r := native_subquotient (P.expr e) R A (good.tensorSystem e) B
    f inj h sur (native_tensor e real)
  let d := TensorExpr.x.dual
  let U := c.X.tensorSystem d
  let z : Box i V.dual := ⟨b.coord,U.weight,U.grade,U.ω,b.c,U.bud⟩
  exact ⟨z,rfl,A.tensorSystem d,native_plus (native_tensor d r) (extract_tate b good real hi t u m)⟩

theorem Smoothing.measured_dual [CurveCriterion] {b : CurveInduction H}
    {n r : Type} [DecidableEq n] [Fintype n] [DecidableEq r] [Fintype r]
    [Nonempty n] [Nonempty r] {L : Coeff b.star.U.H (n × r)}
    (h : Smoothing Y b L) (hi : Complex.I ∈ H.E) (fr : Framed Y)
    (a : Extract Y V.dual) (w : Weight V) : MeasuredOnOpen V := by
  obtain ⟨d,_,K,g,op,_,run⟩ := h.native hi fr
  refine ⟨K,g,⟨d,op⟩,?_⟩
  intro i ρ gen
  obtain ⟨b,e,bg,bn,_⟩ := run i ρ gen
  have c := (a.pull g).dual b bg bn (g.le hi)
  rw [Panel.pull_dual,bidual] at c
  obtain ⟨z,p,zg,zn⟩ := c
  exact ⟨z,p.trans e,zg,w.at_pull g z,zn⟩

end JSP1045.Prym
#print axioms JSP1045.Prym.Smoothing.measured_dual
