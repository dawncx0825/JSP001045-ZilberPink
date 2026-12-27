import JSP1045.PrymGraphPoint
import JSP1045.PrymGraphRealizes
import JSP1045.PrymGraphTwist

/-! A comparison in a marked fibre persists under a change of the
central chart. This only transports the same ray and the same logarithm. -/
noncomputable section
set_option maxHeartbeats 470000
namespace JSP1045.Prym.Graph
open Matrix Function OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Groups
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent HodgeMetric
open Lattice.Chart Bank FlagGeneration.CurveDetection
open scoped unitInterval
variable {S T J : Hall} {b : CurveInduction S} {o : Hom J b.Y.H}
    {z : o.ψ b.t = 0} {n l k d : Type} [DecidableEq n] [Fintype n]
    [Fintype l] [DecidableEq l] [Fintype k] [Fintype d]
    {V : Coeff (H b) n} {R : Model b V}
    {M : Panel 2 J l} {D : Matrix n d J.A} {E : Matrix l d J.A}
    {P : Matrix n n ℚ} {i : Matrix n k ℚ} {j : Matrix l k ℚ}

private lemma move_mark {y y' : b.Y.Pt} (eq : y = y') {p : I → (H b).Mark} {w : I → ℂ}
    (a : Approach b p w y) (c : Approach b p w y') {N : Matrix n n ℂ} {C : GL n ℂ}
    {A : (H b).Mark → GL n ℂ} (L : FaceLimit b y A N C) :
    ∃ L' : FaceLimit b y' A N C, L'.marked c = L.marked a := by
  subst y'
  exact ⟨L,rfl⟩

variable [Current] {u : Pass J S} {r : b.x.comp o = u.toHom}
    {s : J.Mark} {a : MarkedRay (H b) (basicEdge b o z) (J.loc s).toRingHom}

theorem AtPoint.baseChange (h : AtPoint R (basicArc r a) M D E P i j)
    (f : Pass T J) {t : T.Mark} (e : f.lift t = s)
    {u' : Pass T S} (r' : b.x.comp (o.comp f.toHom) = u'.toHom)
    (z' : (o.comp f.toHom).ψ b.t = 0) :
    AtPoint R (basicArc r' (basicPull z f rfl z' a
      ((f.loc_lift t).symm.trans (congrArg J.loc e)))) (M.pull f) (D.map f.ψ) (E.map f.ψ) P i j := by
  subst s
  let v := basicPull (b := b) z f rfl z' a (f.loc_lift t).symm
  refine ⟨h.square,?_,h.mono,h.large,h.shear,h.lo,h.hi,h.w₀,h.w₁,?_⟩
  · have ih := h.inertia
    rw [basic_inertia] at ih
    rw [basic_inertia]
    have eq : a.inertia = v.inertia := basicPush_inertia (b := b) z f rfl v (f.loc_lift t).symm
    exact (congrArg (fun q => (V.tr _ _ q).val) eq.symm).trans ih
  obtain ⟨N,C,nil,L,flag,span⟩ := h.periods
  obtain ⟨L',eq⟩ := move_mark (congrArg o.pt (f.loc_lift t))
    (basicArc r a).approach (basicArc r' v).approach L
  refine ⟨N,C,nil,L',?_⟩
  dsimp only
  rw [eval_cols,eval_cols]
  rw [← eq] at flag span
  exact ⟨flag,span⟩

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.AtPoint.baseChange
