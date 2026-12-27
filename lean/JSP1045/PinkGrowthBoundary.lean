import JSP1045.PinkGrowthLift
import JSP1045.PinkGrowthProject

/-! A Lie-algebraic criterion for the dimension of every finite projective
system of automorphic forms. The half-plane, including all its boundary
translations and its holomorphic normalization, is constructed here. -/
noncomputable section
namespace JSP1045.PinkGrowth
open OAI.AlgebraicGeometry.ZilberPink Pink PurePeriod AG
open OAI.NumberTheory.Transcendence Groups Matrix Analytic Set
open QGrp Hodge PointedDomain JSP1045.PinkBridge
attribute [local instance 100] LieRing.ofAssociativeRing
open scoped Matrix.Norms.Operator

variable {m : PointedDomain} {l : m.PureDomainData} {size : m.moves → ℝ}

def Recession (size : m.moves → ℝ) (C : ℝ) (g : m.moves) : Prop :=
  ∃ (H E : m.P.lie) (hH : H ∈ m.D.V) (hE : E ∈ m.D.V), ⁅H,E⁆ = E ∧
    H - Complex.I • E ∈ (m.h m.pt).day ∧ ‖H.val‖ ≤ C ∧ ‖E.val‖ ≤ C ∧
    ∀ t : ℝ, 2 * size g ≤ size (g * (realFlow hE t * realFlow hH (-Real.log 2)))

lemma Recession.ray (l : m.PureDomainData) {C : ℝ} {g : m.moves}
    (r : Recession size C g) : Nonempty (MatrixRay l.directStage size
      (Real.exp (‖Complex.I / 2‖ * C) * Real.exp (‖-Real.log 2‖ * C)) g) := by
  have : Nonempty m.P.n := l.nonempty
  obtain ⟨H,E,hH,hE,h,hd,bH,bE,gain⟩ := r
  refine ⟨⟨realLift hH hE g,realLift_one hH hE g,realLift_hol hH hE h _ hd g,
    realLift_poly hH hE g h l,?_,back H E g,regular_back g h,back_imag hH hE g,
    adjust H E,adjust_bound bH bE,adjust_normal g⟩⟩
  intro t
  rw [realLift,Complex.mul_I_re,Complex.ofReal_im,neg_zero,add_zero,one_div,Real.log_inv]
  exact gain _

theorem recession_dim {L : FlagLine l.directStage} {Γ : Subgroup m.moves} {C : Set m.dom}
    {τ M : ℝ} {d : ℕ} (F : FormSystem L Γ) (h : HasDim m.pt d)
    (nonzero : ∀ x ∈ C, ∃ j, (F.f j).val x ≠ 0)
    (pos : ∀ g, 0 < size g) (ct : Continuous size)
    (K : Set m.moves) (compact : IsCompact K)
    (cover : ∀ g, τ ≤ size g → ∃ k ∈ Γ, k * g ∈ K)
    (rays : ∀ g, size g < τ → Recession size M g) :
    dimZ (F.map '' C) ≤ d :=
  project_dim F h nonzero pos ct K compact cover fun g hg => (rays g hg).ray l

end JSP1045.PinkGrowth
#print axioms JSP1045.PinkGrowth.recession_dim
