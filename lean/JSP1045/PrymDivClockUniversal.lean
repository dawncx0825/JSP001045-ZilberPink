import JSP1045.PrymDivClockMove
import JSP1045.PrymDivTateBasic

/-! One scalar correction suffices simultaneously after every base change
and for every section of the chart over the divisor. -/
noncomputable section
set_option maxHeartbeats 390000
namespace JSP1045.Prym.Cusp
open Matrix Filter _root_.Topology OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Tangent Coefficients
open Jacobi FlagGeneration.CurveDetection Lattice.Chart
open LegendreFamily
open scoped unitInterval Matrix.Norms.Operator
local notation "tail" => 𝓝[>] (0:I)
local notation "η" => algebraMap ℚ ℂ
local notation "ρ" => algebraMap ℚ ℚ_[2]

variable [Current] {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {S : Hall} {b : CurveInduction S} {W : Coeff (LegendreFamily.line E).H Ix}

private lemma shrink {R T : ℝ} (hR : 0 < R) (hT : 0 < T) :
    ∃ u : I, 0 < u ∧ 0 < (u:ℝ) * R ∧ (u:ℝ) * R ≤ T := by
  have p := lt_min hR hT
  let u : I := ⟨min R T / R,(div_pos p hR).le,(div_le_one hR).mpr (min_le_left _ _)⟩
  have eq : (u:ℝ) * R = min R T := div_mul_cancel₀ _ hR.ne'
  exact ⟨u,show 0 < min R T / R from div_pos p hR,eq.symm ▸ p,eq.le.trans (min_le_right _ _)⟩

theorem Normalized.all_marks (n : Normalized W) (good : W.Good)
    (p : Pass (H b) (LegendreFamily.line E).H)
    (t : p.ψ ((LegendreFamily.line E).X ()) = b.star.loc.ψ b.t)
    (h : E ≤ S.E) :
    ∃ F : Factor S, ∀ (D : Hall) (g : Pass D S) (o : Hom D b.Y.H) (z : o.ψ b.t = 0),
      b.x.comp o = g.toHom → ∀ s : D.Mark,
      ∃ (a : MarkedRay (H b) (Bank.basicEdge b o z) (D.loc s).toRingHom)
        (β : Matrix Unit Ix ℚ),
        TateMark ((F.pull (b.x.comp b.star.loc)).coeff (W.pull p)) s a β := by
  let w := b.x.comp b.star.loc
  obtain ⟨o₀,r₀,z₀,_⟩ := b.reach 1 one_ne_zero
  obtain ⟨R,hR,m⟩ := Bank.basic_radial o₀ z₀ (S.loc S.zero)
  obtain ⟨a₀,ha₀⟩ := m R hR le_rfl
  have face : (Bank.basicEdge b o₀ z₀).base.comp b.x.ψ = (Hom.id S).ψ := congrArg Hom.ψ r₀
  obtain ⟨β,F,v,l,ar,i⟩ := n.ray (s := S.zero) good p t h w b.x.ψ face rfl a₀
  rw [tate_row] at l
  have init : TateMark ((F.pull w).coeff (W.pull p)) S.zero a₀ β :=
    ⟨v,l,ar,twist_fixed a₀ w b.x.ψ rfl (W.pull p) F β i⟩
  obtain ⟨A⟩ := clock_map (b := b) p t h o₀ z₀
  refine ⟨F,fun D g o z r s => ?_⟩
  obtain ⟨T,hT,m'⟩ := Bank.basic_radial o z (D.loc s)
  obtain ⟨u,hu,pos,small⟩ := shrink hR hT
  obtain ⟨d,hd⟩ := m' _ pos small
  obtain ⟨B⟩ := clock_map (b := b) p t h o z
  have face' : (Bank.basicEdge b o z).base.comp b.x.ψ = g.ψ := congrArg Hom.ψ r
  have eq := A.same (RayCut.clip a₀ u hu) B d (RayCut.clip_positive a₀ ha₀ u hu) hd
  exact ⟨d,A.move B g.toHom w b.x.ψ b.x.ψ face rfl face' rfl good F (init.clip hu) eq⟩

theorem Normalized.all_basic (n : Normalized W) (good : W.Good)
    (p : Pass (H b) (LegendreFamily.line E).H)
    (t : p.ψ ((LegendreFamily.line E).X ()) = b.star.loc.ψ b.t)
    (h : E ≤ S.E) :
    ∃ F : Factor S, ∀ (D : Hall) (g : Pass D S) (o : Hom D b.Y.H) (z : o.ψ b.t = 0),
      b.x.comp o = g.toHom → ∀ s : D.Mark,
      ∃ (a : Bank.Arc b o z (D.loc s)) (β : Matrix Unit Ix ℚ),
        let V := (F.pull (b.x.comp b.star.loc)).coeff (W.pull p)
        Function.Surjective β.mulVec ∧
        Tendsto (fun i => β.map η * (V.P (a.lift i)).val) tail
          (𝓝 (((Panel.tate 2 D (-1)).P s).val * (dRow D).map (D.eval s))) ∧
        (∀ q : D.Route (D.loc s) (D.loc s),
          ((Panel.tate 2 D (-1)).tr s s q).val * β.map ρ =
            β.map ρ * (V.tr _ _ (a.up a q)).val) ∧
        β.map ρ * (V.tr _ _ a.inertia).val = β.map ρ := by
  obtain ⟨F,m⟩ := n.all_marks (b := b) good p t h
  refine ⟨F,fun D g o z r s => ?_⟩
  obtain ⟨d,β,k⟩ := m D g o z r s
  refine ⟨Bank.basicArc r d,β,k.onto,?_,fun q => ?_,?_⟩
  · rw [tate_row]
    exact k.cmp
  · rw [Bank.basic_up]
    exact k.ar q
  rw [Bank.basic_inertia]
  exact k.fixed

end JSP1045.Prym.Cusp
#print axioms JSP1045.Prym.Cusp.Normalized.all_basic
