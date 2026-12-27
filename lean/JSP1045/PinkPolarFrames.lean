import JSP1045.PinkPolarPlane
import JSP1045.PinkPolarSurface
import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.LineRepresentation

/-! Holomorphic readings of moderate automorphic forms in the polynomial
flag frame. The estimates use the inverse frame and the real orbit lift. -/
noncomputable section
namespace JSP1045.PinkBridge.PolarPlane
open OAI.AlgebraicGeometry.ZilberPink Pink Hodge PointedDomain PurePeriod
open OAI.NumberTheory.Transcendence Groups Matrix Analytic Set Filter Topology
open scoped PointedDomain Matrix.Norms.Operator Plot
open JSP1045.PinkGrowth AG
open scoped OAI.NumberTheory.Transcendence.PeriodRelations.ZetaDeterminant
attribute [local instance 100] LieRing.ofAssociativeRing

variable {m : PointedDomain} {ι α : Type} [Fintype ι] [Fintype α]
  {ε : ℝ} {G : (ι ⊕ α → ℂ) → m.moves}
  {n : ι → RealLie m.P} {S : Side m α}

lemma inv_bound (S : Side m α) (H : RealLie m.P) (pos : ∀ i, ⁅H,n i⁆ = n i) :
    Soft (principal (area ι α ε)) (fun u => 2 + ‖u‖)
      (fun u => m.P.mat ((flagLift n S u)⁻¹)) := by
  have q : ContinuousOn (fun w => m.P.mat (S.r w)⁻¹) (Metric.closedBall 0 2) := by
    intro w hw
    exact (m.P.continuous_mat.continuousAt.comp
      (S.hol w (by simpa [Metric.mem_closedBall] using hw)).continuousAt.inv).continuousWithinAt
  obtain ⟨B,b⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn q
  have t : Soft (principal (area ι α ε)) (fun u => 2 + ‖u‖)
      (fun u => m.P.mat ((S.r (u ∘ Sum.inr))⁻¹)) := by
    apply (Soft.const B).of_le
    exact eventually_principal.mpr fun u hu => b _ (by simpa [Metric.mem_closedBall] using hu.2.le)
  have h : Soft (principal (area ι α ε)) (fun u => 2 + ‖u‖) (fun u => u ∘ Sum.inl) := by
    refine Soft.pi (fun i => Soft.self.of_le (.of_forall fun u => ?_))
    exact (norm_le_pi_norm u (Sum.inl i : ι ⊕ α)).trans (le_add_of_nonneg_left (by norm_num))
  simp_rw [flagLift,_root_.mul_inv_rev,m.P.mat_mul]
  exact t.matmul (τ_soft_inv H pos h)

variable {l : m.PureDomainData}

def frame (S : Side m α) (n : ι → RealLie m.P) (L : FlagLine l.directStage)
    (u : ι ⊕ α → ℂ) : L.m → ℂ :=
  L.R (m.P.mat (flagLift n S u)) *ᵥ L.baseGenerator

lemma frame_undo (S : Side m α) (n : ι → RealLie m.P) (L : FlagLine l.directStage)
    (u : ι ⊕ α → ℂ) :
    L.R (m.P.mat ((flagLift n S u)⁻¹)) *ᵥ frame S n L u = L.baseGenerator := by
  rw [frame,mulVec_mulVec,← map_mul,← m.P.mat_mul,inv_mul_cancel,m.P.mat_one,map_one,one_mulVec]

lemma frame_ne (S : Side m α) (n : ι → RealLie m.P) (L : FlagLine l.directStage)
    (u : ι ⊕ α → ℂ) : frame S n L u ≠ 0 := by
  intro e
  have q := frame_undo S n L u
  rw [e,mulVec_zero] at q
  exact L.baseGenerator_ne q.symm

namespace RealLift
variable (h : RealLift n S.s G ε)
include h

lemma frame_mem (L : FlagLine l.directStage) {u} (hu : u ∈ area ι α ε) :
    frame S n L u ∈ L.line (point G u) := by
  have e : l.directStage.F (point G u) =
      OAI.NumberTheory.Transcendence.MumfordTate.Spec.push (m.P.mat (flagLift n S u))
        (l.directStage.F l.directStage.o) := (h.align_flag hu).push
  rw [FlagLine.line,e,L.push (m.P.mat (flagLift n S u)) (flagLift n S u).val.isUnit]
  exact ⟨_,L.baseGenerator_mem,rfl⟩

lemma form_bound (L : FlagLine l.directStage) (w : L.formSpace ⊥) :
    Soft (principal (area ι α ε)) (fun u => 2 + ‖u‖) (fun u => w.val (point G u)) := by
  have b : Soft (principal (area ι α ε)) (fun u => 2 + ‖u‖)
      (fun u => l.directStage.size (G u)) := ((Soft.const 2).add h.bound.norm).add h.inv.norm
  exact (L.form w).soft.pull (p := point G) tendsto_top
    (b.radius_smul (d := fun _ => l.directStage.o) (.const _))

lemma reading (H : RealLie m.P) (pos : ∀ i, ⁅H,n i⁆ = n i)
    (L : FlagLine l.directStage) (w : L.formSpace ⊥) :
    ∃ f : (ι ⊕ α → ℂ) → ℂ,
      (∀ u ∈ area ι α ε, AnalyticAt ℂ f u ∧ f u • frame S n L u = w.val (point G u)) ∧
      Soft (principal (area ι α ε)) (fun u => 2 + ‖u‖) f := by
  let f (u : ι ⊕ α → ℂ) := L.baseFunctional
    (L.R (m.P.mat ((flagLift n S u)⁻¹)) *ᵥ w.val (point G u))
  refine ⟨f,fun u hu => ⟨?_,?_⟩,(((inv_bound S H pos).lamp L).mulVec (h.form_bound L w)).clm _⟩
  · have a : HolAt (fun u => m.P.mat ((flagLift n S u)⁻¹)) u :=
      QGrp.regAt_mat.mp (QGrp.regAt_inv (flagLift_hol n S hu))
    have t : HolAt f u := (((L.hol _).comp a).lit_mulVec
      (((L.form w).hol _).comp (h.hol hu))).lit_clm L.baseFunctional
    exact t.analyticAt
  · obtain ⟨c,e⟩ := L.line_mul (h.frame_mem L hu) (frame_ne S n L u) ((L.form w).mem _)
    unfold f
    rw [← e,mulVec_smul,frame_undo,map_smul,L.baseFunctional_baseGenerator,smul_eq_mul,mul_one]

end RealLift

theorem passes (l : m.PureDomainData) (S : Side m α) (hG : RealLift n S.s G ε)
    (pair : ∀ i j, ⁅n i,n j⁆ = 0) (H : RealLie m.P) (pos : ∀ i, ⁅H,n i⁆ = n i)
    (d : (ι → ℝ) → m.moves) (e : ∀ a, (d a).val = τ n (Complex.ofReal ∘ a)) :
    Passes l G d ε := by
  refine ⟨fun _ h => hG.hol h,fun _ h => hG.slice_iso l h,fun u hu a => ?_,fun L =>
    ⟨frame S n L,fun u _ => frame_ne S n L u,fun u _ a => ?_,hG.reading H pos L⟩⟩
  · have eq : G (u + slide α a) = d a * G u := Subtype.ext (by
      rw [Subgroup.coe_mul,e,hG.shift _ hu])
    rw [point,point,eq,mul_smul]
  · change frame S n L _ = L.R (m.P.mat (d a).val) *ᵥ frame S n L u
    rw [frame,frame,flagLift_shift S pair,e,m.P.mat_mul,map_mul,mulVec_mulVec]

end JSP1045.PinkBridge.PolarPlane
#print axioms JSP1045.PinkBridge.PolarPlane.passes
