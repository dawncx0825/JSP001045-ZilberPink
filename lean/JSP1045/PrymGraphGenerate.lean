import JSP1045.PrymGraphFinish
import JSP1045.PrymGraphBoth

/-! Generate the final system after a dense finite pass out of
the chosen smoothing base. -/
noncomputable section
set_option maxHeartbeats 630000
namespace JSP1045.Prym
open AlgebraicGeometry CategoryTheory SFT Matrix Function
open OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Period Jacobi Coefficients FlagGeneration.CurveDetection
open HallTile MumfordTate.Spec Lattice.Chart Tangent Transport Graph Near
attribute [local instance] Tangent.Edge.current
local notation "ρ" => algebraMap ℚ ℚ_[2]
variable [GeometricPeriods.Tin] [Geo.Mixed] {K : Hall} {X : SNC K.A} {ι : Type}
    {w : ι → (base (Sp K.A) ⟶ X.U)} {N k : ℕ} {Z : MarkedSmoothing X w N}
    (Y : MarkedSmoothing X w N)
    {V : Coeff Y.C.star.U.H (Fin k)} {R : Model Y.C.toCurveInduction V}
    (L : LogChange Y.C V R) {j : Hom L.J Y.C.Y.H}
    {H J : Hall} {l r : Type} [Fintype l] [DecidableEq l] [Fintype r] [DecidableEq r]
    {M : Panel 2 H l} {Q : Panel 2 J r} {v : Pass Y.J J} {t : Pass Y.J H}

theorem MarkedSmoothing.generate_samples (h : L.Focus j)
    (gv : V.Good) (src : Z.Source Y V) (wt : V.w = 1)
    (hd : ∀ x, X.U.π.rdim x = 1)
    (pc : PathConnectedSpace (X.U.pt (K.seat (K.loc K.zero))))
    (minus : MinusAction Y.C.star.U.H Y.cov.curve Y.cov.flip V.toArithmeticSystem)
    (dt : DenseFinite t) (d : (Q.pull v).Map (M.pull t)) (ep : d.Epi) (sm : Q.Sound)
    (a : MarkedRay Y.C.star.U.H (Bank.basicEdge Y.C.toCurveInduction j h.2.1)
      (L.J.loc L.J.zero).toRingHom)
    (P : Matrix (Fin k) (Fin k) ℚ)
    (G : (Fin k → ℚ_[2]) → (r → ℚ_[2]) → Prop)
    (read : ∀ x y, G x y ↔ (x,y) ∈ spanGraph (overQ G))
    (ac : Bank.Relayed L.u (Bank.basicArc h.1 a) V.toArithmeticSystem
      ((Q.pull v).pull L.u).toArithmeticSystem G)
    {q : ℕ} (i : Matrix (Fin k) (Fin q) ℚ) (p : Matrix r (Fin q) ℚ)
    (sur : Function.Surjective p.mulVec)
    (e : ∀ x y, overQ G x y ↔ ∃ u, i *ᵥ u = x ∧ p *ᵥ u = y)
    (base : Injective Y.J.a.toRingHom)
    {d₀ : Type} [Fintype d₀] (D : Matrix (Fin k) d₀ L.J.A) (E : Matrix r d₀ L.J.A)
    (graph : L.Samples h Q v a P i p D E)
    (unit : L.UnitSamples h Q v a P (overQ G)) : Generated M := by
  let A := Y.normalClock
  have ac' := ac
  have eq : G = fun x y => (x,y) ∈ spanGraph (overQ G) :=
    funext fun x => funext fun y => propext (read x y)
  rw [eq,← Panel.pull_comp] at ac'
  obtain ⟨C,s⟩ := Graph.support h.1 V a _ _ ac'
  obtain ⟨_,zw⟩ := A.coupled_good V gv wt
  refine MarkedSmoothing.generate_focus (Z := Z) (Y := A) (L := L) h gv src zw Y.normalized
    hd pc minus (v := t) (M := M) dt C ?_
  intro F
  refine LogChange.OnFrames.post d ep ?_
  obtain ⟨T,U,β,-,nm,rel,-,-,faces⟩ := A.clock_relation Y.normalized
  refine (L.twist C).consume (L.twist_focus C h) (A.clockPanel F) Q v a
    (overQ G) i p (C.good_first Y.C gv) sm P graph.1.square ?_ e graph.1.mono sur s nm faces rel
    src.grade_bounds (congrFun A.spec.grade 0) (congrFun A.spec.grade 1) ?_
  · have hi := graph.1.inertia
    rw [Bank.basic_inertia] at hi
    exact (congrArg Units.val (Graph.unchanged a V C)).trans hi
  exact L.from_samples h Q v a P i p D E (A.clockPanel F) (overQ G) gv base e nm faces rel
    src.grade_bounds (congrFun A.spec.grade 0) (congrFun A.spec.grade 1) graph unit C

end JSP1045.Prym
#print axioms JSP1045.Prym.MarkedSmoothing.generate_samples
