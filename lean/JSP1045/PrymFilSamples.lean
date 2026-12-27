import JSP1045.PrymGraphSamples
import JSP1045.PrymFilActor
import JSP1045.PrymFilUnit

/-! The unit column can be constructed before the choice of frame,
character, and local refinement of the face. -/
noncomputable section
set_option maxHeartbeats 370000
namespace JSP1045.Prym.Graph
open Matrix Function OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Groups
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent HodgeMetric
open Lattice.Chart Bank FlagGeneration.CurveDetection
open scoped unitInterval
local notation "η" => algebraMap ℚ ℂ
local notation "ρ" => algebraMap ℚ ℚ_[2]
variable {S T J : Hall} {b : CurveInduction S} {o : Hom J b.Y.H}
    {z : o.ψ b.t = 0} {n : Type} [DecidableEq n] [Fintype n]
    {V : Coeff (H b) n} (R : Model b V)

def AtUnit [Current] {s : J.Mark} (v : Arc b o z (J.loc s))
    (d : n → J.A) (P : Matrix n n ℚ) (x : n → ℚ) : Prop :=
  P * P = 0 ∧ (V.tr _ _ v.inertia).val = 1 + P.map ρ ∧ P *ᵥ x = 0 ∧
    ∃ (N : Matrix n n ℂ) (C : GL n ℂ), IsNilpotent N ∧
      ∃ lim : FaceLimit b (o.pt (J.loc s)) R.localCoeff.P N C,
        (lim.marked v.approach).val *ᵥ (J.eval s ∘ d) = η ∘ x

private lemma same_mark {y y' : b.Y.Pt} (eq : y = y') {p : I → (H b).Mark} {w : I → ℂ}
    (a : Approach b p w y) (c : Approach b p w y') {N : Matrix n n ℂ} {C : GL n ℂ}
    {A : (H b).Mark → GL n ℂ} (L : FaceLimit b y A N C) :
    ∃ L' : FaceLimit b y' A N C, L'.marked c = L.marked a := by
  subst y'
  exact ⟨L,rfl⟩

variable [Current] {u : Pass J S} {r : b.x.comp o = u.toHom}
    {s : J.Mark} {a : MarkedRay (H b) (basicEdge b o z) (J.loc s).toRingHom}
    {d : n → J.A} {P : Matrix n n ℚ} {x : n → ℚ} {W : Coeff (H b) (Fin 2)}
    {R}

theorem AtUnit.baseChange (h : AtUnit R (basicArc r a) d P x)
    (f : Pass T J) {t : T.Mark} (e : f.lift t = s) {m : Type} [Fintype m] [DecidableEq m]
    {A : T.Mark → Matrix m (n × Fin 2) ℂ}
    (G : Rows (b := b) (o.comp f.toHom) (R.pair W) A)
    {u' : Pass T S} (r' : b.x.comp (o.comp f.toHom) = u'.toHom) :
    TwoStep.MarkValue R G r' (basicPull z f rfl G.zero a
      ((f.loc_lift t).symm.trans (congrArg J.loc e))) P x (T.eval t ∘ (f.ψ ∘ d)) := by
  subst s
  let v := basicPull (b := b) z f rfl G.zero a (f.loc_lift t).symm
  obtain ⟨sq,hi,hx,N,C,nil,L,eq⟩ := h
  obtain ⟨L',eq'⟩ := same_mark (congrArg o.pt (f.loc_lift t))
    (basicArc r a).approach (basicArc r' v).approach L
  refine ⟨sq,?_,hx,N,C,nil,L',?_⟩
  · rw [basic_inertia] at hi
    have q : a.inertia = v.inertia := basicPush_inertia (b := b) z f rfl v (f.loc_lift t).symm
    exact (congrArg (fun q => (V.tr _ _ q).val) q.symm).trans hi
  rw [← eq'] at eq
  rw [f.eval_lift] at eq
  exact eq

end JSP1045.Prym.Graph

namespace JSP1045.Prym.LogChange
open Filter _root_.Topology Matrix Function OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Period Jacobi Coefficients FlagGeneration.CurveDetection
open HallTile MumfordTate.Spec Lattice.Chart Tangent Transport Graph
attribute [local instance] Tangent.Edge.current
local notation "ρ" => algebraMap ℚ ℚ_[2]
variable {S H : Hall} {α : Type} [Fintype α] {n l : Type}
    [DecidableEq n] [Fintype n] [DecidableEq l] [Fintype l]
    {B : FreeBase (hallChart S) α} {V : Coeff B.star.U.H n}
    {R : Model B.toCurveInduction V} (L : LogChange B V R)
    {j : Hom L.J B.Y.H} (h : L.Focus j)
    (M : Panel 2 H l) (v : Pass S H)
    (a : MarkedRay B.star.U.H (Bank.basicEdge B.toCurveInduction j h.2.1)
      (L.J.loc L.J.zero).toRingHom)
    (P : Matrix n n ℚ) (E : (n → ℚ) → (l → ℚ) → Prop)

def UnitSamples : Prop :=
  ProjectiveAt a V P ∧ ∃ (d : n → L.J.A) (x : n → ℚ) (w : l → ℚ),
    AtUnit R (Bank.basicArc (b := B.toCurveInduction) h.1 a) d P x ∧
    x ≠ 0 ∧ x ∈ P.mulVecLin.range ∧ E x w ∧ w ≠ 0 ∧
    (∀ᶠ q in 𝓝 (1 : L.J.Anchor), ((M.pull (v.comp L.u)).tr _ _ q).val *ᵥ (ρ ∘ w) = ρ ∘ w) ∧
    ∀ s : L.J.Mark, Injective (L.J.eval s) →
      ∃ b : MarkedRay B.star.U.H (Bank.basicEdge B.toCurveInduction j h.2.1)
        (L.J.loc s).toRingHom, ∃ N y, AtUnit R (Bank.basicArc (b := B.toCurveInduction) h.1 b) d N y

end JSP1045.Prym.LogChange
#print axioms JSP1045.Prym.Graph.AtUnit.baseChange
