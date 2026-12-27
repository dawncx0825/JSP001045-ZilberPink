import JSP1045.PinkGrowthBoundary
import JSP1045.PinkGrowthDilation
import JSP1045.PinkGrowthSection

/-! Lifting real affine half-planes, retaining that both real flows stay
in the derived group. -/
noncomputable section
namespace JSP1045.PinkGrowth
open OAI.AlgebraicGeometry.ZilberPink Pink
open OAI.NumberTheory.Transcendence Groups Set Matrix
open QGrp Hodge
attribute [local instance 100] LieRing.ofAssociativeRing
open scoped Matrix.Norms.Operator

variable {m : PointedDomain} {H : QGrp} {a : m.P.Hom H}

lemma real_moves_of_red (r : m.P.Red) : m.moves ≤ m.P.pts ℝ := by
  refine m.moves_le.trans (sup_le le_rfl ?_)
  have h := m.D.drop.le
  rw [m.P.red_iff.mp r] at h
  intro g hg
  rw [(QGrp.QSub.mem_bot g).mp (h hg)]
  exact one_mem _

def push_real (r : m.P.Red) (a : m.P.Hom H) (g : m.moves) : H.pts ℝ :=
  ⟨a g.val,a.mem_pts (real_moves_of_red r g.property)⟩

def DerivedRecession (size : m.moves → ℝ) (C : ℝ) (g : m.moves) : Prop :=
  ∃ (h e : m.P.lie) (hh : h ∈ m.D.V) (he : e ∈ m.D.V),
    ⁅h,e⁆ = e ∧ h - Complex.I • e ∈ (m.h m.pt).day ∧ ‖h.val‖ ≤ C ∧ ‖e.val‖ ≤ C ∧
    (∀ t : ℝ, (realFlow hh t).val ∈ commutator m.P) ∧
    (∀ t : ℝ, (realFlow he t).val ∈ commutator m.P) ∧
    ∀ t : ℝ, 2 * size g ≤ size (g * (realFlow he t * realFlow hh (-Real.log 2)))

lemma push_flow {e : m.P.lie} (he : e ∈ m.D.V) (a : m.P.Hom H) (t : ℝ) :
    a (realFlow he t).val = H.ex (t • a.d e) := by
  change a (m.P.ex (t • e)) = _
  rw [a.map_ex,← Complex.coe_smul,map_smul,Complex.coe_smul]

lemma lift_retreat (r : m.P.Red) (ha : a.Adjoint) (s : AdjointSection a)
    {size : H.pts ℝ → ℝ} {τ M : ℝ}
    (rays : ∀ g, size g < τ → Retreat size ((m.h m.pt).map a) M g) :
    ∃ B, ∀ g : m.moves, size (push_real r a g) < τ →
      DerivedRecession (size ∘ push_real r a) B g := by
  obtain ⟨B,b,nb⟩ := s.bound
  refine ⟨B*M,fun g thin => ?_⟩
  obtain ⟨h,e,br,day,nh,ne,gain⟩ := rays _ thin
  have real (v : RealLie H) : s.lift v.val ∈ m.D.V :=
    m.D.stain.clear_le (s.real _ v.property)
  have der (v : RealLie H) (t : ℝ) : (realFlow (real v) t).val ∈ commutator m.P := by
    change m.P.ex (t • s.lift v.val) ∈ _
    rw [← Complex.coe_smul,← map_smul]
    exact s.derived _
  refine ⟨_,_,real h,real e,(s.bracket ..).symm.trans (congrArg s.lift (congrArg Subtype.val br)),
    day_of_adjoint ha _ ?_,(nb _).trans (mul_le_mul_of_nonneg_left nh b.le),
    (nb _).trans (mul_le_mul_of_nonneg_left ne b.le),der h,der e,fun t => ?_⟩
  · rw [map_sub,map_smul,s.section_d,s.section_d]
    exact day
  apply gain t
  change a (g.val * ((realFlow (real e) t).val * (realFlow (real h) _).val)) = _
  rw [map_mul,map_mul,push_flow,push_flow,s.section_d,s.section_d]
  rfl

end JSP1045.PinkGrowth
#print axioms JSP1045.PinkGrowth.lift_retreat
