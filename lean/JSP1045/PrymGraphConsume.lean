import JSP1045.PrymGraphGoals
import JSP1045.PrymGraphLaunch
import JSP1045.PrymFilActual
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.CompatibleMapsResults

/-! Pass from the common rational reference graph and the two geometric
comparisons to all the framed subquotient diagrams. -/
noncomputable section
set_option maxHeartbeats 420000
namespace JSP1045.Prym.LogChange
open Matrix Function OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Period Jacobi Coefficients FlagGeneration.CurveDetection
open HallTile MumfordTate.Spec Lattice.Chart Tangent Transport Graph Near
attribute [local instance] Tangent.Edge.current
variable {S H : Hall} {α : Type} [Fintype α] {n l k : Type}
    [DecidableEq n] [Fintype n] [DecidableEq l] [Fintype l] [DecidableEq k] [Fintype k]
    {B : FreeBase (hallChart S) α} {V : Coeff B.star.U.H n}
    {R : Model B.toCurveInduction V} (L : LogChange B V R)
    {j : Hom L.J B.Y.H} (h : L.Focus j) (W : Coeff B.star.U.H (Fin 2))
    (M : Panel 2 H l) (v : Pass S H)
    (a : MarkedRay B.star.U.H (Bank.basicEdge B.toCurveInduction j h.2.1)
      (L.J.loc L.J.zero).toRingHom)
    (E : (n → ℚ) → (l → ℚ) → Prop) (i : Matrix n k ℚ) (p : Matrix l k ℚ)

local notation "ρ" => algebraMap ℚ ℚ_[2]
attribute [local instance] HorizontalClosure.holds

theorem consume [GeometricPeriods.Tin] (gv : V.Good) (sm : M.Sound)
    (P : Matrix n n ℚ) (sq : P * P = 0)
    (hi : (V.tr _ _ a.inertia).val = 1 + P.map ρ)
    (e : ∀ x y, E x y ↔ ∃ u, i *ᵥ u = x ∧ p *ᵥ u = y)
    (inj : Injective i.mulVec) (sur : Surjective p.mulVec)
    (ac : Supported a V (M.pull (v.comp L.u)).toArithmeticSystem
      (fun x y => (x,y) ∈ spanGraph E))
    {D : Matrix (Fin 2) (Fin 2) ℂ} {C : GL (Fin 2) ℂ}
    (nm : D^2 = 0)
    (hw : ∀ y : B.Y.Pt, y B.t = 0 → FaceLimit B.toCurveInduction y W.P D C)
    (rel : D * C.val = C.val * Cusp.N)
    (grades : ∀ i, 0 ≤ V.grade i ∧ V.grade i ≤ 1) (g₀ : W.grade 0 = 1) (g₁ : W.grade 1 = 0)
    (cmp : L.Comparisons h W M v a E i p) : L.OnFrames h W M v := by
  intro T f pf op m A G F sx gr Z
  let b := carry a pf (o' := j.comp f.toHom) rfl G.zero
  have ib : (V.tr _ _ b.inertia).val = 1 + P.map ρ := by
    unfold b
    rw [← carry_inertia a pf rfl]
    exact hi
  obtain ⟨col,unit⟩ := cmp T f pf op m A G F sx gr Z
  obtain ⟨sh,U,g,pg,dg,eg,act⟩ := refine_action a V _ _ ac pf op
    (o' := j.comp f.toHom) rfl G.zero
  have ht : HasTate F.panel :=
    fun _ q u => L.frame_tate F h gv Z nm hw rel grades g₀ g₁ b P sq ib q u
  refine launch R G (L.retract_pass h f) Z b F M ((v.comp L.u).comp f)
    gv sx sm P sq ib e inj sur sh g pg dg eg ?_ col unit ht
  rw [Panel.pull_comp M (v.comp L.u) f]
  exact act

end JSP1045.Prym.LogChange
#print axioms JSP1045.Prym.LogChange.consume
