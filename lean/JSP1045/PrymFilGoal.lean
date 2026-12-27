import JSP1045.PrymFilOutput
import JSP1045.PrymGraphGoals
import JSP1045.PrymFilActual
import JSP1045.PrymFilRatio

/-! One actual algebraic column suffices on every principal frame.
A nonzero open graph class rigidifies the scalar action. -/
noncomputable section
set_option maxHeartbeats 480000
namespace JSP1045.Prym.LogChange
open Filter _root_.Topology Matrix Function OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems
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

variable {T : Hall} {f : Pass T L.J} (pf : f.Pointed) {m : Type} [Fintype m] [DecidableEq m]
    {A : T.Mark → Matrix m (n × Fin 2) ℂ}
    {G : Bank.Rows (b := B.toCurveInduction) (j.comp f.toHom) (R.pair W) A}
    (F : G.Frame) (Z : Cusp.ClockRows B.toCurveInduction (j.comp f.toHom) G.zero W)
local notation "endRay" => carry a pf (o' := j.comp f.toHom) rfl G.zero


include h Z in
theorem graph_unit (gv : V.Good) (P : Matrix n n ℚ)
    (e : ∀ x y, E x y ↔ ∃ u, i *ᵥ u = x ∧ p *ᵥ u = y)
    (inj : Injective i.mulVec)
    {D : Matrix (Fin 2) (Fin 2) ℂ} {C : GL (Fin 2) ℂ}
    (nm : D^2 = 0)
    (hw : ∀ y : B.Y.Pt, y B.t = 0 → FaceLimit B.toCurveInduction y W.P D C)
    (rel : D * C.val = C.val * Cusp.N)
    (grades : ∀ i, 0 ≤ V.grade i ∧ V.grade i ≤ 1) (g₀ : W.grade 0 = 1) (g₁ : W.grade 1 = 0)
    (pr : ProjectiveAt a V P)
    (d : n → T.A)
    (rat : ∀ t : T.Mark, Injective (T.eval t) → ∃ b' : MarkedRay B.star.U.H
      (Bank.basicEdge B.toCurveInduction (j.comp f.toHom) G.zero) (T.loc t).toRingHom,
        ∃ N y, TwoStep.MarkValue R G (L.retract_pass h f) b' N y (T.eval t ∘ d))
    {x : n → ℚ}
    (val : TwoStep.MarkValue R G (L.retract_pass h f) (endRay) P x (T.eval T.zero ∘ d))
    (nz : x ≠ 0) (im : x ∈ P.mulVecLin.range)
    {w : l → ℚ} (ew : E x w) (nw : w ≠ 0)
    (fix : ∀ᶠ q in 𝓝 (1 : T.Anchor), (((M.pull ((v.comp L.u).comp f)).toArithmeticSystem).tr _ _ q).val *ᵥ (ρ ∘ w) = ρ ∘ w)
    (U : Hall) (u : Pass U T) (pu : u.Pointed) (du : DenseFinite u) (_et : u.ψ.Etale)
    (act : Acts (endRay) V ((M.pull ((v.comp L.u).comp f)).toArithmeticSystem) (fun x y => (x,y) ∈ spanGraph E) u pu) :
    EventuallyUnit (F.panel.pull u) :=
  TwoStep.unit_on_graph R G (L.retract_pass h f) Z F gv (L.row_bounds F h gv
    ⟨2,nm⟩ hw rel grades g₀ g₁) (endRay) ((M.pull ((v.comp L.u).comp f)).toArithmeticSystem) e inj
    (ProjectiveAt.refine a V pr pf (o' := j.comp f.toHom) rfl G.zero)
    d rat val nz im ew nw fix u pu du act
end JSP1045.Prym.LogChange
#print axioms JSP1045.Prym.LogChange.graph_unit
