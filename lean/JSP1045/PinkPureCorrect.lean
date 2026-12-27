import JSP1045.PinkPureAdjust

/-! Correct an approximating word by right multiplication from a compact
set in the moving frame. This preserves polynomial growth in both directions. -/
noncomputable section
namespace JSP1045.PinkGrowth
open OAI.AlgebraicGeometry.ZilberPink Pink Hodge PointedDomain PurePeriod
open OAI.NumberTheory.Transcendence Groups Matrix Analytic Set Filter Topology
open scoped PointedDomain Matrix.Norms.Operator Plot RealApproximation Satin
open scoped OAI.NumberTheory.Transcendence.PeriodRelations.ZetaDeterminant
open JSP1045.PinkBridge.PolarPlane
attribute [local instance 100] LieRing.ofAssociativeRing

variable {m : PointedDomain} {G : QGrp} {ι α : Type} [Fintype ι] [Fintype α]

lemma adjust_identity (v y : RealLie G) (hy : ⁅y,v⁆ = 0) (w : G.pts ℝ) (b k x a : G)
    (e : w.val = G.ex (Complex.I • y.val) * b * k)
    (h : x = G.ex (Complex.I • (move w (v - y)).val) * a) :
    w.val * x = G.ex (Complex.I • v.val) * b * (k*a) := by
  have d : w.val * G.ex (Complex.I • (move w (v - y)).val) =
      G.ex (Complex.I • (v.val - y.val)) * w.val := by
    change w.val * G.ex (Complex.I • G.ad w.val⁻¹ (v.val - y.val)) = _
    rw [← map_smul,G.ex_ad,inv_inv,← mul_assoc,mul_inv_cancel_left]
  have eq : G.ex (Complex.I • (v.val - y.val)) * G.ex (Complex.I • y.val) =
      G.ex (Complex.I • v.val) := by
    have c : ⁅v.val,y.val⁆ = 0 :=
      congrArg Subtype.val (show ⁅v,y⁆ = 0 from by rw [← lie_skew,hy,neg_zero])
    have r : ⁅Complex.I • (v.val - y.val),Complex.I • y.val⁆ = 0 := by
      rw [smul_lie,lie_smul,sub_lie,c,lie_self,sub_zero,smul_zero,smul_zero]
    rw [← G.ex_add _ _ (sub_eq_zero.mp (congrArg Subtype.val r)),← smul_add,sub_add_cancel]
  rw [h,← mul_assoc,d,e,← mul_assoc,← mul_assoc,eq,mul_assoc]

lemma area_slide {ε : ℝ} (u : ι ⊕ α → ℂ) (hu : u ∈ area ι α ε) (a : ι → ℝ) :
    u + slide α a ∈ area ι α ε := by
  refine ⟨fun i => by simpa [slide] using hu.1 i,?_⟩
  have e : (u + slide α a) ∘ Sum.inr = u ∘ Sum.inr := funext fun i => by simp [slide]
  rw [e]; exact hu.2

lemma on_compact_soft {Y X E : Type} [TopologicalSpace Y] [NormedAddCommGroup E]
    {U : Set X} {K : Set Y} {β : X → ℝ} {d : X → Y} {a : Y → E} (ck : IsCompact K)
    (ca : ContinuousOn a K) (dc : MapsTo d U K) :
    Soft (principal U) β (fun u => a (d u)) := by
  obtain ⟨B,b⟩ := ck.exists_bound_of_continuousOn ca
  exact (Soft.const B).of_le (eventually_principal.mpr fun u hu => b _ (dc hu))

variable (A : AtHodge (m.h m.pt)) {ρ : ℝ} (adj : Adjustable A ρ)
    (S : Side m α) {ε : ℝ} {n : ι → RealLie m.P}
    (w : (ι ⊕ α → ℂ) → m.P.pts ℝ) (y : (ι ⊕ α → ℂ) → RealLie m.P)
    (cw : ContinuousOn w (area ι α ε))
    (cy : ContinuousOn (fun u => A.J (y u)) (area ι α ε))
    (wm : ∀ u ∈ area ι α ε, (w u).val ∈ m.moves)
    (ws : ∀ u ∈ area ι α ε, ∀ a : ι → ℝ, w (u+slide α a) = w u)
    (ys : ∀ u ∈ area ι α ε, ∀ a : ι → ℝ, y (u+slide α a) = y u)
    (wy : ∀ u ∈ area ι α ε, ∃ k ∈ (m.h m.pt).dawn, (w u).val =
      m.P.ex (Complex.I • (y u).val) * (S.s (u ∘ Sum.inr)).val * k)
    (comm : ∀ u ∈ area ι α ε, ∀ i, ⁅y u,n i⁆ = 0)
    (small : ∀ u ∈ area ι α ε, ‖A.J (move (w u) (imWord n u - y u))‖ < ρ)
    (lw : Soft (principal (area ι α ε)) (fun u => 2 + ‖u‖) (fun u => m.P.mat (w u).val))
    (rw' : Soft (principal (area ι α ε)) (fun u => 2 + ‖u‖) (fun u => m.P.mat (w u).val⁻¹))

include adj cw cy wm ws ys wy comm small lw rw' in
theorem Adjustable.correct :
    ∃ f : (ι ⊕ α → ℂ) → m.P, ContinuousOn f (area ι α ε) ∧
      (∀ u ∈ area ι α ε, f u ∈ m.moves) ∧
      (∀ u ∈ area ι α ε, ∀ a : ι → ℝ, f (u+slide α a) = f u) ∧
      (∀ u ∈ area ι α ε, ∃ k ∈ (m.h m.pt).dawn, f u =
        m.P.ex (Complex.I • (imWord n u).val) * (S.s (u ∘ Sum.inr)).val * k) ∧
      Soft (principal (area ι α ε)) (fun u => 2 + ‖u‖) (fun u => m.P.mat (f u)) ∧
      Soft (principal (area ι α ε)) (fun u => 2 + ‖u‖) (fun u => m.P.mat (f u)⁻¹) := by
  obtain ⟨a,ca,ha⟩ := adj
  let d (u) := A.J (move (w u) (imWord n u - y u))
  have k : MapsTo d (area ι α ε) (Metric.closedBall 0 ρ) := by
    intro u hu
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (small u hu).le
  have c : ContinuousOn d (area ι α ε) := by
    apply moving_cont A cw
    simp only [map_sub]
    exact (imWord_cont A n).continuousOn.sub cy
  let f u := (w u).val * (a (d u)).val
  have cv := continuous_subtype_val.comp_continuousOn ca
  refine ⟨f,(continuous_subtype_val.comp_continuousOn cw).mul (cv.comp c k),
    fun u hu => mul_mem (wm u hu) (a (d u)).property,?_,?_,?_,?_⟩
  · intro u hu t
    simp only [f,d,imWord_slide,ws u hu t,ys u hu t]
  · intro u hu
    obtain ⟨b,hb,eb⟩ := wy u hu
    obtain ⟨e,he,ee⟩ := ha _ (small u hu)
    have eq : ⁅y u,imWord n u⁆ = 0 := by
      simp only [imWord,lie_sum,lie_smul,comm u hu,smul_zero,Finset.sum_const_zero]
    exact ⟨_,mul_mem hb he,adjust_identity _ _ eq (w u) _ b _ e eb ee⟩
  · have l := m.P.continuous_mat.comp_continuousOn cv
    exact (lw.matmul (on_compact_soft (isCompact_closedBall ..) l k)).congr
      (.of_forall fun _ => (m.P.mat_mul ..).symm)
  · have l := m.P.continuous_mat.comp_continuousOn cv.inv
    exact ((on_compact_soft (isCompact_closedBall ..) l k).matmul rw').congr
      (.of_forall fun u => by simp only [f,Pi.inv_apply,Function.comp_apply,_root_.mul_inv_rev,m.P.mat_mul])

end JSP1045.PinkGrowth
#print axioms JSP1045.PinkGrowth.Adjustable.correct
