import JSP1045.PrymDivTateRay
import JSP1045.PrymDivBasicExists

/-! At any retraction to the central face, the normalized Legendre
coefficient has the one-dimensional Tate quotient after a scalar twist
from the base. The comparison uses the ordinary branch of the unit axis. -/
noncomputable section
set_option maxHeartbeats 310000
namespace JSP1045.Prym.Cusp
open Matrix Filter _root_.Topology OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Tangent Coefficients LegendreFamily
open Jacobi FlagGeneration.CurveDetection Lattice.Chart
open scoped unitInterval Matrix.Norms.Operator
local notation "tail" => 𝓝[>] (0:I)
local notation "η" => algebraMap ℚ ℂ
local notation "ρ" => algebraMap ℚ ℚ_[2]

variable [Current] {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {S : Hall} {b : CurveInduction S} {o : Hom S b.Y.H}
    {W : Coeff (LegendreFamily.line E).H Ix}

lemma twist_fixed {U : Hall} {e : Edge S.A U.A} {x : S.Pt}
    (a : MarkedRay U e x.toRingHom) (w : Hom U S) (f : S.A →+* e.A)
    (t : e.loc.comp f = w.ψ) (Y : Coeff U Ix) (F : Factor S)
    (β : Matrix Unit Ix ℚ) (fix : β.map ρ * (Y.tr _ _ a.inertia)⁻¹.val = β.map ρ) :
    β.map ρ * (((F.pull w).coeff Y).tr _ _ a.inertia).val = β.map ρ := by
  change β.map ρ * (((F.pull w).system Y.toArithmeticSystem).tr _ _ a.inertia).val = _
  rw [Factor.system_val,F.edge_inertia w f t a,Units.val_one,map_one,one_smul]
  exact (congrArg (fun C => C * (Y.tr _ _ a.inertia).val) fix).symm.trans
    (by simp only [Matrix.mul_assoc,Units.inv_mul,Matrix.mul_one])

theorem Normalized.basic (n : Normalized W) (good : W.Good)
    (p : Pass (H b) (LegendreFamily.line E).H)
    (t : p.ψ ((LegendreFamily.line E).X ()) = b.star.loc.ψ b.t)
    (h : E ≤ S.E) (z : o.ψ b.t = 0) (r : b.x.comp o = Hom.id S) (s : S.Mark) :
    ∃ (a : Bank.Arc b o z (S.loc s)) (β : Matrix Unit Ix ℚ) (F : Factor S),
      let V := (F.pull (b.x.comp b.star.loc)).coeff (W.pull p)
      Function.Surjective β.mulVec ∧
      Tendsto (fun i => β.map η * (V.P (a.lift i)).val) tail
        (𝓝 (((Panel.tate 2 S (-1)).P s).val * (dRow S).map (S.eval s))) ∧
      (∀ q : S.Route (S.loc s) (S.loc s),
        ((Panel.tate 2 S (-1)).tr s s q).val * β.map ρ =
          β.map ρ * (V.tr _ _ (a.up a q)).val) ∧
      β.map ρ * (V.tr _ _ a.inertia).val = β.map ρ := by
  obtain ⟨d⟩ := Bank.basic_exists o z (S.loc s)
  let w := b.x.comp b.star.loc
  have face : (Bank.basicEdge b o z).base.comp b.x.ψ = .id _ := congrArg Hom.ψ r
  obtain ⟨β,F,v,l,ar,i⟩ := n.ray (s := s) good p t h w b.x.ψ face rfl d
  have rr : b.x.comp o = (Pass.id S).toHom := r
  refine ⟨Bank.basicArc rr d,β,F,v,l,fun q => ?_,?_⟩
  · rw [Bank.basic_up]
    exact ar q
  · rw [Bank.basic_inertia]
    exact twist_fixed d w b.x.ψ rfl (W.pull p) F β i

end JSP1045.Prym.Cusp
#print axioms JSP1045.Prym.Cusp.Normalized.basic
