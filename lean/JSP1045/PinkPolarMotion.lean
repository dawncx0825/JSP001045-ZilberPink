import OAI.AlgebraicGeometry.ZilberPink.Pink.DerivedAction
import OAI.AlgebraicGeometry.ZilberPink.Pink.EulerCoordinates

/-! Motion on a connected mixed domain fixing the weight −2 layer. -/
noncomputable section
namespace JSP1045.PinkBridge
open OAI.AlgebraicGeometry.ZilberPink Pink Pink.PointedDomain
open OAI.NumberTheory.Transcendence Groups Matrix QGrp Hodge
attribute [local instance 100] LieRing.ofAssociativeRing
open scoped Matrix.Norms.Operator

variable {G : QGrp} {U : G.QSub} {h : Hodge G}

private lemma axis_central (v : h.WeightReality U) (X Z : G.lie)
    (hz : Z ∈ U.skin) : ⁅h.axis X,Z⁆ = 0 := by
  have hx : X ∈ h.adj.W 0 := by
    rw [(h.weights_iff₁ U.le).mp v.weights]
    simp
  have mem : ⁅X,Z⁆ ∈ U.skin := by
    rw [← v.bottom] at hz ⊢
    exact h.bracket_W (by decide) hx hz
  have eq := ad_bracket (h score) X Z
  rw [v.ad_u _ mem,v.ad_u _ hz,lie_smul] at eq
  change ⁅X - G.ad (h score) X,Z⁆ = 0
  rw [sub_lie,sub_eq_zero]
  exact smul_right_injective _ (mul_ne_zero score.1.ne_zero score.2.ne_zero) eq

private lemma adjoint_ex_fix {Y Z : G.lie} (e : ⁅Y,Z⁆ = 0) : G.ad (G.ex Y) Z = Z := by
  have c : Commute Y.val Z.val := sub_eq_zero.mp (congrArg Subtype.val e)
  have c' : Commute (G.mat (G.ex Y)) Z.val := c.exp_left
  apply Subtype.ext
  rw [G.ad_val,c'.eq,mul_assoc,← G.mat_mul,mul_inv_cancel,G.mat_one,mul_one]

/-- Elements acting on the chosen component that preserve rational
polarizations and fix each central coordinate. -/
def polarMoves (m : PointedDomain) : Subgroup m.P where
  carrier := {g | g ∈ m.moves ∧ g ∈ m.P.charter.inside ∧
    ∀ Z ∈ m.D.stain.skin, m.P.ad g Z = Z}
  one_mem' := ⟨one_mem _,one_mem _,fun _ _ => by simp⟩
  mul_mem' := by
    rintro g f ⟨hg,cg,eg⟩ ⟨hf,cf,ef⟩
    exact ⟨mul_mem hg hf,mul_mem cg cf,fun Z hz => by
      rw [map_mul,Module.End.mul_apply,ef Z hz,eg Z hz]⟩
  inv_mem' := by
    rintro g ⟨hg,cg,eg⟩
    refine ⟨inv_mem hg,inv_mem cg,fun Z hz => ?_⟩
    calc m.P.ad g⁻¹ Z = m.P.ad g⁻¹ (m.P.ad g Z) := by rw [eg Z hz]
         _ = Z := by rw [← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one]; rfl

variable (m : PointedDomain)

theorem polarMoves_le : polarMoves m ≤ m.moves := fun _ hg => hg.1

theorem stride_polar (x y : m.dom) : stride x y ∈ polarMoves m := by
  refine ⟨m.spring_moves (m.stride_spring x y),m.spring_charter (m.stride_spring x y),?_⟩
  let p := m.D.pace (m.D.armature x.val) y.val
  obtain ⟨X,-,e⟩ := ((m.h x).axis_bij m.D.steam
    (m.D.score_mem _) (m.D.types _)).surjOn p.property
  intro Z hz
  change m.P.ad (m.P.ex p.val) Z = Z
  rw [← e]
  exact adjoint_ex_fix (axis_central (m.D.varnish x.val) X Z hz)

theorem polar_transitive (x y : m.dom) :
    ∃ g ∈ polarMoves m, m.act g x = y :=
  trail_of_stride (polarMoves_le m) (stride_polar m) x y

#print axioms polar_transitive
end JSP1045.PinkBridge
