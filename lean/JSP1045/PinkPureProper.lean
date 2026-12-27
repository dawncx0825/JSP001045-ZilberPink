import JSP1045.PinkPureDecay
import JSP1045.PinkPureBranch

/-! The boundary comparison needed to construct algebraic targets.
The comparison is pointwise, and the finite-dimensionality comes
from the half-plane growth argument. -/

noncomputable section
namespace JSP1045.PinkBridge

open OAI.AlgebraicGeometry.ZilberPink Pink PurePeriod AG
open OAI.NumberTheory.Transcendence Analytic Filter Topology Set
open JSP1045.PinkGrowth
open _root_.AlgebraicGeometry

variable {s : PureDomain} {L : FlagLine s} {Γ : Subgroup s.G}

theorem boundary_of_decay {I : Type} [Fintype I] {b : L.formSpace Γ}
    (z : I → L.formSpace Γ) (dec : ∀ i, Decays (z i)) {A : ℝ} (a : 0 < A)
    (dom : ∀ g : s.G, ∃ i, ‖reading L b.val g‖ ≤ A * ‖reading L (z i).val g‖ ^ 2) :
    Boundary b := by
  classical
  refine ⟨I,inferInstance,z,fun M => ?_⟩
  let K := A * (|M| + 1)
  have kp : 0 < K := by unfold K; positivity
  choose C hc e using fun i => dec i K⁻¹ (inv_pos.mpr kp)
  refine ⟨⋃ i, C i,isCompact_iUnion hc,fun x nx h => ?_⟩
  obtain ⟨g,-,rfl⟩ := s.trans s.o x
  obtain ⟨i,hi⟩ := dom g
  have n : 0 < ‖reading L b.val g‖ :=
    norm_pos_iff.mpr fun eq => nx ((reading_act (L.form b) g).symm.trans (by rw [eq,zero_smul]))
  let r := ‖reading L (z i).val g‖
  have rp : 0 < r := lt_of_le_of_ne (norm_nonneg _) fun eq => by
    change _ ≤ A * r ^ 2 at hi
    rw [← eq] at hi
    exact (n.not_ge (by simpa using hi))
  have a' : r ≤ K * r^2 := calc
    _ = ‖reading L b.val g‖ * ‖ratio ((z i).val (g • s.o)) (b.val (g • s.o))‖ := by
      unfold r
      rw [reading_ratio (L.form (z i)) (L.form b) g nx,norm_mul]
    _ ≤ (A * r^2) * (|M| + 1) := mul_le_mul hi ((h i).trans ((le_abs_self _).trans
      (le_add_of_nonneg_right zero_le_one))) (norm_nonneg _) (n.le.trans hi)
    _ = _ := by unfold K; ring
  have k : K⁻¹ ≤ r := by
    rw [inv_le_iff_one_le_mul₀ kp]
    exact (mul_le_mul_iff_left₀ rp).mp (by rw [one_mul,mul_assoc,mul_left_comm r K,← sq]; exact a')
  obtain ⟨l,hl,m⟩ := e i g k
  exact ⟨l,hl,mem_iUnion.mpr ⟨i,m⟩⟩

/-- A complete system with enough boundary denominators and jets. -/
structure ProperSystem (F : FormSystem L Γ) : Prop where
  complete : F.Complete
  nz (x) : ∃ j, (F.f j).val x ≠ 0
  inside (x) : F.map x ∈ F.good
  imm (x) : HolImmersionAt F.map x

theorem proper_system [FiniteDimensional ℂ (L.formSpace Γ)] {I : Type} [Finite I]
    (jets : ∀ x, TangentForms Γ L I x)
    (bd : ∀ x : s.D, ∃ b : L.formSpace Γ, Boundary b ∧ b.val x ≠ 0) :
    ∃ F : FormSystem L Γ, ProperSystem F := by
  obtain ⟨F,c,e⟩ := FormSystem.choose_complete (L := L) (Γ := Γ) Boundary
  refine ⟨F,c,fun x => ?_,fun x => ?_,fun x => ?_⟩
  · obtain ⟨i,-,n⟩ := e x (bd x)
    exact ⟨i,n⟩
  · obtain ⟨i,h,n⟩ := e x (bd x)
    exact mem_iUnion.mpr ⟨⟨i,h⟩,(FormList.norm_project F.f n).1⟩
  · obtain ⟨u,hu⟩ := FormList.family_of_tangent (jets x)
    exact c.immersion hu

namespace ProperSystem
variable {F : FormSystem L Γ} (p : ProperSystem F)

instance good_lc (F : FormSystem L Γ) : Fact (ZLC F.good) := ⟨F.good_open.zlc⟩

def eval (x : s.D) : F.good := ⟨F.map x,p.inside x⟩

theorem eval_imm (x : s.D) : HolImmersionAt p.eval x :=
  HolImmersionAt.of_comp (g := Subtype.val) regAt_subtype_val
    (regAt_subtype.mpr (p.imm x).holAt) (p.imm x)

theorem eval_compact (C : Set F.good) (k : IsCompact C) :
    ∃ U : Set s.D, IsCompact U ∧ ∀ x, p.eval x ∈ C → ∃ g ∈ Γ, g • x ∈ U := by
  obtain ⟨U,u,e⟩ := p.complete.compact p.nz (k.image continuous_subtype_val)
    (by rintro _ ⟨y,-,rfl⟩; exact y.property)
  exact ⟨U,u,fun x hx => e x ⟨p.eval x,hx,rfl⟩⟩

theorem as_branch {m : PointedDomain} {l : m.PureDomainData} {K : m.Level}
    {L : FlagLine l.directStage} {F : FormSystem L (m.deck K)}
    (w : ProperSystem F) : Nonempty (Branch m) := by
  refine ⟨{ level := K
            Y := F.good
            smooth := F.good_open.openImm_val.smooth inferInstance
            qp := imm_val.quasiProjective inferInstance
            f := w.eval
            imm := w.eval_imm
            inv := fun g hg x => Subtype.ext (F.invariant (g := ⟨g,m.Gamma_moves K hg⟩) hg x)
            compact := ?_ }⟩
  intro C k
  obtain ⟨U,u,e⟩ := w.eval_compact C k
  refine ⟨U,u,fun x hx => ?_⟩
  obtain ⟨g,hg,k⟩ := e x hx
  exact ⟨g.val,hg,k⟩

end ProperSystem

end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.boundary_of_decay
#print axioms JSP1045.PinkBridge.proper_system
#print axioms JSP1045.PinkBridge.ProperSystem.as_branch
