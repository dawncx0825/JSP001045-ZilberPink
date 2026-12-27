import JSP1045.PrymGraphConsume
import JSP1045.PrymGraphPost
import JSP1045.PrymFocusGenerate
import JSP1045.PrymDivNormalClock
import JSP1045.PrymGraphRational

/-! The observed graph can land in an auxiliary relative cohomology
system. The cover which is dense and finite is the one to the final
target, after specializing the moving points. -/
noncomputable section
set_option maxHeartbeats 630000
namespace JSP1045.Prym
open AlgebraicGeometry CategoryTheory SFT Matrix Function
open OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Period Jacobi Coefficients FlagGeneration.CurveDetection
open HallTile MumfordTate.Spec Lattice.Chart Tangent Transport Graph Near
attribute [local instance] Tangent.Edge.current
local notation "ρ" => algebraMap ℚ ℚ_[2]
variable [GeometricPeriods.Tin] [Geo.Mixed] {K : Hall} {X : SNC K.A} {ι : Type} [Finite ι]
    {w : ι → (base (Sp K.A) ⟶ X.U)} {N k : ℕ} {Z : MarkedSmoothing X w N}
    (Y : MarkedSmoothing X w N)
    {V : Coeff Y.C.star.U.H (Fin k)} {R : Model Y.C.toCurveInduction V}
    (L : LogChange Y.C V R) {j : Hom L.J Y.C.Y.H}
    {H J : Hall} {l r : Type} [Fintype l] [DecidableEq l] [Fintype r] [DecidableEq r]
    {M : Panel 2 H l} {Q : Panel 2 J r} {v : Pass K J} {t : Pass K H}

theorem MarkedSmoothing.generate_graph (h : L.Focus j)
    (gv : V.Good) (src : Z.Source Y V) (wt : V.w = 1)
    (hd : ∀ x, X.U.π.rdim x = 1)
    (pc : PathConnectedSpace (X.U.pt (K.seat (K.loc K.zero))))
    (minus : MinusAction Y.C.star.U.H Y.cov.curve Y.cov.flip V.toArithmeticSystem)
    (dt : DenseFinite t) (d : (Q.pull v).Map (M.pull t)) (ep : d.Epi) (sm : Q.Sound)
    (a : MarkedRay Y.C.star.U.H (Bank.basicEdge Y.C.toCurveInduction j h.2.1)
      (L.J.loc L.J.zero).toRingHom)
    (P : Matrix (Fin k) (Fin k) ℚ) (sq : P * P = 0)
    (hi : (V.tr _ _ a.inertia).val = 1 + P.map ρ)
    (G : (Fin k → ℚ_[2]) → (r → ℚ_[2]) → Prop)
    (read : ∀ x y, G x y ↔ (x,y) ∈ spanGraph (overQ G))
    (ac : Bank.Relayed L.u (Bank.basicArc h.1 a) V.toArithmeticSystem
      ((Q.pull (v.comp (Y.g.comp Y.u))).pull L.u).toArithmeticSystem G)
    {q : ℕ} (i : Matrix (Fin k) (Fin q) ℚ) (p : Matrix r (Fin q) ℚ)
    (inj : Function.Injective i.mulVec) (sur : Function.Surjective p.mulVec)
    (e : ∀ x y, overQ G x y ↔ ∃ u, i *ᵥ u = x ∧ p *ᵥ u = y)
    (cmp : ∀ C F : Factor Y.J, (L.twist C).Comparisons (L.twist_focus C h)
      (Y.normalClock.clockPanel F) Q (v.comp (Y.g.comp Y.u)) a (overQ G) i p) : Generated M := by
  let A := Y.normalClock
  have eq : G = fun x y => (x,y) ∈ spanGraph (overQ G) :=
    funext fun x => funext fun y => propext (read x y)
  rw [eq,← Panel.pull_comp] at ac
  obtain ⟨C,s⟩ := Graph.support h.1 V a _ _ ac
  obtain ⟨_,zw⟩ := A.coupled_good V gv wt
  refine MarkedSmoothing.generate_focus (Z := Z) (Y := A) (L := L) h gv src zw Y.normalized hd pc minus (v := t.comp (Y.g.comp Y.u)) (M := M) (dt.comp Y.change.1) C ?_
  intro F
  have epi : ∃ u : (Q.pull (v.comp (Y.g.comp Y.u))).Map (M.pull (t.comp (Y.g.comp Y.u))), u.Epi := by
    rw [Panel.pull_comp,Panel.pull_comp M]
    exact ⟨d.pull (Y.g.comp Y.u),(d.pull_epi _).mpr ep⟩
  obtain ⟨u,hu⟩ := epi
  refine LogChange.OnFrames.post u hu ?_
  obtain ⟨T,E,β,-,nm,rel,-,-,faces⟩ := A.clock_relation Y.normalized
  refine (L.twist C).consume (L.twist_focus C h) (A.clockPanel F) Q (v.comp (Y.g.comp Y.u)) a
    (overQ G) i p (C.good_first Y.C gv) sm P sq ?_ e inj sur s nm faces rel src.grade_bounds
    (congrFun A.spec.grade 0) (congrFun A.spec.grade 1) (cmp C F)
  exact (congrArg Units.val (Graph.unchanged a V C)).trans hi

end JSP1045.Prym
#print axioms JSP1045.Prym.MarkedSmoothing.generate_graph
