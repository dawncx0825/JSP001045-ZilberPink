import JSP1045.PrymGraphRational

import JSP1045.PrymFilSamples
import JSP1045.PrymRelayPre
import JSP1045.PrymRelayAxial

/-! A single choice of algebraic columns only has to meet the period
comparison at generic marks. The zero mark is one of them. -/
noncomputable section
set_option maxHeartbeats 410000
namespace JSP1045.Prym.LogChange
open Matrix Function OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Period Jacobi Coefficients FlagGeneration.CurveDetection
open HallTile MumfordTate.Spec Lattice.Chart Tangent Transport Graph Near
attribute [local instance] Tangent.Edge.current
local notation "L₂" => ℚ_[2]
variable {S J : Hall} {α : Type} [Fintype α] {n l d : Type}
    [DecidableEq n] [Fintype n] [DecidableEq l] [Fintype l] [Fintype d]
    {B : FreeBase (hallChart S) α} {V : Coeff B.star.U.H n}
    {R : Model B.toCurveInduction V} (L : LogChange B V R)
    {j : Hom L.J B.Y.H} (h : L.Focus j)
    (Q : Panel 2 J l) (v : Pass S J)
    (D : Matrix n d L.J.A) (E : Matrix l d L.J.A)

def Collection : Prop :=
  ∀ s : L.J.Mark, Injective (L.J.eval s) →
    ∃ (a : MarkedRay B.star.U.H (Bank.basicEdge B.toCurveInduction j h.2.1)
          (L.J.loc s).toRingHom)
      (G : (n → L₂) → (l → L₂) → Prop) (P : Matrix n n ℚ)
      (q : ℕ) (i : Matrix n (Fin q) ℚ) (p : Matrix l (Fin q) ℚ),
      Certified V (Bank.basicArc h.1 a) (Q.pull (v.comp L.u)) P i p (overQ G) ∧
      Sketch R (Bank.basicArc h.1 a) (Q.pull (v.comp L.u)) D E i p ∧
      (∀ x y, G x y ↔ (x,y) ∈ spanGraph (overQ G)) ∧
      ∀ eq : s = L.J.zero,
        Bank.Relayed L.u (Bank.basicArc (x := L.J.loc L.J.zero) h.1 (eq ▸ a)) V.toArithmeticSystem
          ((Q.pull v).pull L.u).toArithmeticSystem G ∧
        L.UnitSamples h Q v (eq ▸ a) P (overQ G)

theorem collect (base : Injective S.a.toRingHom) (data : L.Collection h Q v D E) :
    ∃ (a : MarkedRay B.star.U.H (Bank.basicEdge B.toCurveInduction j h.2.1)
          (L.J.loc L.J.zero).toRingHom)
      (G : (n → L₂) → (l → L₂) → Prop) (P : Matrix n n ℚ)
      (q : ℕ) (i : Matrix n (Fin q) ℚ) (p : Matrix l (Fin q) ℚ),
      (∀ x y, G x y ↔ (x,y) ∈ spanGraph (overQ G)) ∧
      Bank.Relayed L.u (Bank.basicArc h.1 a) V.toArithmeticSystem
        ((Q.pull v).pull L.u).toArithmeticSystem G ∧
      Surjective p.mulVec ∧ (∀ x y, overQ G x y ↔ ∃ u, i *ᵥ u = x ∧ p *ᵥ u = y) ∧
      L.Samples h Q v a P i p D E ∧ L.UnitSamples h Q v a P (overQ G) := by
  obtain ⟨a,G,P,q,i,p,cert,sketch,read,main⟩ := data L.J.zero (generic_zero L.op L.pt base)
  refine ⟨a,G,P,q,i,p,read,(main rfl).1,cert.onto,cert.columns,
    ⟨cert.point.finish sketch,?_⟩,(main rfl).2⟩
  intro s hs
  obtain ⟨b,_,N,r,I,J,c,k,_⟩ := data s hs
  exact ⟨b,r,N,I,J,c.point.finish k⟩

end JSP1045.Prym.LogChange
#print axioms JSP1045.Prym.LogChange.collect
