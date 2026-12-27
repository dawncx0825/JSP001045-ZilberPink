import JSP1045.PrymFilGoal
import JSP1045.PrymFilSamples

/-! Arithmetic character twists and pointed changes of frame keep the same unit column. -/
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

def UnitsAtFrames : Prop :=
  ∀ (T : Hall) (f : Pass T L.J) (pf : f.Pointed), f.Principal →
    ∀ (m : ℕ) (A : T.Mark → Matrix (Fin m) (n × Fin 2) ℂ)
      (G : Bank.Rows (b := B.toCurveInduction) (j.comp f.toHom) (R.pair W) A)
      (F : G.Frame),
      F.panel.Sound → Moderate F.panel.P →
      ∀ Z : Cusp.ClockRows B.toCurveInduction (j.comp f.toHom) G.zero W,
      let b := Graph.carry a pf (o' := j.comp f.toHom) rfl G.zero
      let N := M.pull ((v.comp L.u).comp f)
      ∀ (D : Hall) (w : Pass D T) (pw : w.Pointed), DenseFinite w → w.ψ.Etale →
        Acts b V N.toArithmeticSystem (fun x y => (x,y) ∈ spanGraph E) w pw →
        EventuallyUnit (F.panel.pull w)

variable (P : Matrix n n ℚ)
theorem unit_twist (C : Factor S) {s : L.J.Mark}
    (b : MarkedRay B.star.U.H (Bank.basicEdge B.toCurveInduction j h.2.1) (L.J.loc s).toRingHom)
    {d : n → L.J.A} {x : n → ℚ}
    (pt : AtUnit R (Bank.basicArc (b := B.toCurveInduction) h.1 b) d P x) :
    AtUnit (C.model B R) (Bank.basicArc (b := B.toCurveInduction) h.1 b) d P x := by
  refine ⟨pt.1,?_,pt.2.2⟩
  have m := pt.2.1
  rw [Bank.basic_inertia] at m
  rw [Bank.basic_inertia]
  exact (congrArg Units.val (Graph.unchanged b V C)).trans m

theorem UnitSamples.twist (C : Factor S) (sample : L.UnitSamples h M v a P E) :
    (L.twist C).UnitSamples (L.twist_focus C h) M v a P E := by
  obtain ⟨pr,d,x,w,val,nz,im,ew,nw,fix,rat⟩ := sample
  refine ⟨ProjectiveAt.twist a V pr (C.pull (B.x.comp B.star.loc)),
    d,x,w,L.unit_twist h P C a val,nz,im,ew,nw,fix,?_⟩
  intro s hs
  obtain ⟨b,N,y,u⟩ := rat s hs
  exact ⟨b,N,y,L.unit_twist h N C b u⟩

private theorem pull_fixed {J T : Hall} {f : Pass T J} (pf : f.Pointed)
    (m : Panel 2 H l) (u : Pass J H) {w : l → ℚ}
    (fix : ∀ᶠ q in 𝓝 (1 : J.Anchor), ((m.pull u).tr _ _ q).val *ᵥ (ρ ∘ w) = ρ ∘ w) :
    ∀ᶠ q in 𝓝 (1 : T.Anchor),
      ((m.pull (u.comp f)).toArithmeticSystem.tr _ _ q).val *ᵥ (ρ ∘ w) = ρ ∘ w := by
  rw [Panel.pull_comp]
  filter_upwards [(based_near pf).eventually fix] with q hq
  rw [tr_based (m.pull u).toArithmeticSystem f pf q] at hq
  exact hq

theorem UnitSamples.unitsAtFrames (gv : V.Good)
    (e : ∀ x y, E x y ↔ ∃ u, i *ᵥ u = x ∧ p *ᵥ u = y)
    (inj : Injective i.mulVec)
    {D : Matrix (Fin 2) (Fin 2) ℂ} {C : GL (Fin 2) ℂ}
    (nm : D^2 = 0)
    (hw : ∀ y : B.Y.Pt, y B.t = 0 → FaceLimit B.toCurveInduction y W.P D C)
    (rel : D * C.val = C.val * Cusp.N)
    (grades : ∀ i, 0 ≤ V.grade i ∧ V.grade i ≤ 1) (g₀ : W.grade 0 = 1) (g₁ : W.grade 1 = 0)
    (sample : L.UnitSamples h M v a P E) : L.UnitsAtFrames h W M v a E := by
  obtain ⟨pr,d,x,w,val,nz,im,ew,nw,fix,rat⟩ := sample
  intro T f pf op m A G F _ _ Z
  refine L.graph_unit h W M v a E i p pf F Z gv P e inj nm hw rel grades g₀ g₁ pr
    (f.ψ ∘ d) ?_ (val.baseChange f pf G (L.retract_pass h f)) nz im ew nw
    (pull_fixed pf M (v.comp L.u) fix)
  intro t it
  obtain ⟨b,N,y,mark⟩ := rat _ (generic_lift op it)
  exact ⟨_,N,y,mark.baseChange f rfl G (L.retract_pass h f)⟩

end JSP1045.Prym.LogChange
#print axioms JSP1045.Prym.LogChange.UnitSamples.twist
#print axioms JSP1045.Prym.LogChange.UnitSamples.unitsAtFrames
