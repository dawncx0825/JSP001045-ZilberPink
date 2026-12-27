import JSP1045.PinkPureBendCone
import JSP1045.PinkPureBend
import JSP1045.PinkPureAdjust

/-! Replace each block of integral directions by the exact common axis.
An additive regularization in its height permits a neighbourhood of the
closed tube, including the faces of zero height. -/
noncomputable section
namespace JSP1045.PinkGrowth
open OAI.AlgebraicGeometry.ZilberPink Pink PointedDomain PurePeriod
open OAI.NumberTheory.Transcendence Groups Matrix Set Module Filter Topology
open JSP1045.PinkBridge.PolarPlane
attribute [local instance 100] LieRing.ofAssociativeRing
open scoped Matrix.Norms.Operator

lemma block_error {E F I : Type} [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype I]
    {z : I → E} (J : E →ₗ[ℝ] F) {r t : I → ℝ} {ε δ : ℝ} {e : E}
    (p : ∀ i, 0 < r i) (h : ∀ i, -ε < t i)
    (c : ∀ i, ‖J (z i) - J e‖ ≤ δ) (a : 0 ≤ ε)
    (b : ε * (∑ i, r i * ‖J (z i)‖) ≤ δ) :
    let R := ∑ i, (t i + ε)*r i
    ‖J ((∑ i, t i • r i • z i) - R • e)‖ ≤ (1+R)*δ := by
  let u i := (t i + ε) * r i
  let R := ∑ i, u i
  have q (i) : 0 ≤ u i := mul_nonneg (by linarith [h i]) (p i).le
  intro R'
  have eq : ((∑ i, t i • r i • z i) - R' • e) =
      ∑ i, u i • (z i-e) - ∑ i, ε • r i • z i := by
    change _ - (∑ i, u i) • e = _
    rw [Finset.sum_smul,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [smul_sub,show u i = t i * r i + ε * r i from add_mul (t i) ε (r i),add_smul,mul_smul]
    abel
  rw [eq,map_sub,map_sum,map_sum,add_comm (1:ℝ),add_mul,one_mul]
  refine (norm_sub_le ..).trans (add_le_add ?_ ?_)
  · refine (norm_sum_le ..).trans ?_
    change _ ≤ (∑ i, u i)*δ
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    rw [map_smul,map_sub,norm_smul,Real.norm_of_nonneg (q i)]
    exact mul_le_mul_of_nonneg_left (c i) (q i)
  · refine (norm_sum_le ..).trans ?_
    rw [Finset.mul_sum] at b
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) b
    rw [map_smul,map_smul,norm_smul,norm_smul,Real.norm_of_nonneg a,Real.norm_of_nonneg (p i).le]

variable {m : PointedDomain} {ι I α : Type} [Fintype ι] [Fintype I] [Fintype α]
    {b : LieFrame m.P ι} {K : m.Level}
    {W : I → Plane m.P}

structure Fan (b : LieFrame m.P ι) (K : m.Level) (W : I → Plane m.P) where
  line : ∀ i j, W i ≤ W j ∨ W j ≤ W i
  inner : ∀ i, InnerAbelian (W i)
  block : ∀ i, Block b K (W i)

namespace Fan
variable (F : Fan b K W) (A : AtHodge (m.h m.pt)) (p : m.Prime)

abbrev Idx := Σ i : I, (F.block i).I

def n (i : F.Idx) : RealLie m.P := (F.block i.1).vec i.2

lemma n_mem (i : F.Idx) : F.n i ∈ W i.1 := (W i.1).smul_mem _ ((F.block i.1).mem _)
lemma n_ne (i : F.Idx) : F.n i ≠ 0 :=
  smul_ne_zero ((F.block i.1).pos i.2).ne' ((F.block i.1).nz i.2)

lemma n_comm (i j : F.Idx) : ⁅F.n i,F.n j⁆ = 0 := by
  rcases F.line i.1 j.1 with a|a
  · exact (F.inner _).1 _ (a (F.n_mem _)) _ (F.n_mem _)
  exact (F.inner _).1 _ (F.n_mem _) _ (a (F.n_mem _))

lemma common (A : AtHodge (m.h m.pt)) : ∃ H : RealLie m.P, ∀ i, ⁅H,F.n i⁆ = F.n i := by
  classical
  cases isEmpty_or_nonempty I with
  | inl h => exact ⟨0,fun i => (h.false i.1).elim⟩
  | inr h =>
    obtain ⟨i,-,t⟩ := chain_top (U := (Set.univ : Set Unit)) (W := fun i _ => W i)
      Finset.univ Finset.univ_nonempty (fun i j =>
        (F.line i j).imp (fun a _ _ => a) (fun a _ _ => a))
    obtain ⟨v,_,_,h⟩ := (F.inner i).direction A.metric
    exact ⟨⁅v,A.x⁆,fun j => h _ (t _ (Finset.mem_univ _) () trivial (F.n_mem j))⟩

abbrev Input (α : Type) := F.Idx ⊕ α → ℂ

def height (ε : ℝ) (i : I) (u : F.Input α) : ℝ :=
  ∑ j, ((u (.inl ⟨i,j⟩)).im+ε)*(F.block i).r j

def total (i : I) (u : F.Input α) : RealLie m.P :=
  ∑ j, (u (.inl ⟨i,j⟩)).im • (F.block i).vec j

def orbit (u v : F.Input α) := ∃ a : F.Idx → ℝ, v = u + slide α a

variable (S : Side m α)

def base (u : F.Input α) := PrimeReal p (S.s (u ∘ Sum.inr))

def tangent (i : I) (u : F.Input α) := direction A (F.base p S u) (F.inner i)

def axisAt (i : I) (u : F.Input α) := move (F.base p S u) (F.tangent A p S i u)

def space (i : I) (u : F.Input α) := (W i).map (move (F.base p S u)).toLinearEquiv.toLinearMap

def deviation (ε : ℝ) (i : I) (u : F.Input α) :=
  move (F.base p S u) (F.total i u - F.height ε i u • F.tangent A p S i u)


lemma base_cont (ε : ℝ) : ContinuousOn (F.base p S) (area F.Idx α ε) := by
  have c : Continuous (fun u : F.Input α => u ∘ Sum.inr) := by fun_prop
  refine (primeReal_continuous p).comp_continuousOn (S.cont.comp c.continuousOn ?_)
  intro u hu
  simpa [Metric.mem_closedBall,dist_zero_right] using (show ‖u ∘ Sum.inr‖ ≤ 2 from hu.2.le)

lemma base_slide (u : F.Input α) (a : F.Idx → ℝ) :
    F.base p S (u + slide α a) = F.base p S u := by
  have e : (u + slide α a) ∘ Sum.inr = u ∘ Sum.inr := by funext i; simp [slide]
  simp only [base,e]

lemma height_slide (ε : ℝ) (i : I) (u : F.Input α) (a : F.Idx → ℝ) :
    F.height ε i (u + slide α a) = F.height ε i u := by simp [height,slide]

lemma height_cont (ε : ℝ) (i : I) : Continuous (F.height (α:=α) ε i) := by
  unfold height
  fun_prop

lemma height_soft (ε : ℝ) (i : I) :
    Soft (principal (area F.Idx α ε)) (fun u => 2 + ‖u‖) (F.height ε i) := by
  refine Soft.sum (f := fun j (u : F.Input α) =>
    ((u (.inl ⟨i,j⟩)).im+ε)*(F.block i).r j) fun j _ => ?_
  refine Soft.mul (Soft.add ?_ (Soft.const ε)) (.const _)
  refine Soft.self.of_le (.of_forall fun u => ?_)
  exact (Complex.abs_im_le_norm _).trans
    ((norm_le_pi_norm u _).trans (le_add_of_nonneg_left (by norm_num)))


def cap (i : I) (δ : ℝ) := ∑ j, (F.block i).r j * (δ + 2 * ‖A.J A.x‖)

lemma small_cap {δ : ℝ} (hδ : 0 < δ) : ∃ ε : ℝ, 0 < ε ∧ ∀ i, ε * F.cap A i δ ≤ δ := by
  have h : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ i, ε * F.cap A i δ < δ := by
    refine eventually_all.mpr fun i => ?_
    exact ((continuous_id'.mul continuous_const).continuousWithinAt).eventually
      (gt_mem_nhds (show (0:ℝ) * F.cap A i δ < δ by simpa))
  obtain ⟨ε,pε,g⟩ := ((show ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε from self_mem_nhdsWithin).and h).exists
  exact ⟨ε,pε,fun i => (g i).le⟩

variable {ε δ : ℝ}

lemma block_bound (pos : 0 < ε) (small : ∀ i, ε * F.cap A i δ ≤ δ)
    (fit : ∀ w, ∀ i, Fits A p (F.inner i) (F.block i) δ (S.s w))
    (i : I) (u : F.Input α) (hu : u ∈ area F.Idx α ε) :
    ‖A.J (F.deviation A p S ε i u)‖ ≤ (1 + F.height ε i u) * δ := by
  let g := F.base p S u
  have h := (fit (u ∘ Sum.inr) i).1
  apply block_error (z := (F.block i).z) (normMap A g).toLinearMap
    (t := fun j => (u (.inl ⟨i,j⟩)).im) (F.block i).pos
    (fun j => hu.1 _) h pos.le

  refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) pos.le) (small i)
  apply mul_le_mul_of_nonneg_left _ ((F.block i).pos j).le
  exact (norm_le_norm_sub_add _ _).trans (add_le_add (h j) (direction_norm A g _))

lemma steps (pos : 0 < ε) (small : ∀ i, ε * F.cap A i δ ≤ δ) (dp : 0 ≤ δ)
    (fit : ∀ w, ∀ i, Fits A p (F.inner i) (F.block i) δ (S.s w)) :
    Steps A (area F.Idx α ε) (fun u => 2 + ‖u‖) F.orbit (F.space p S) δ
      (F.height ε) (F.axisAt A p S) (F.deviation A p S ε) := by
  refine ⟨fun i => (direction_continuous A _).comp_continuousOn (F.base_cont p S ε),
    fun i => (F.height_cont ε i).continuousOn,?_,?_,?_,F.height_soft ε,?_,?_,
    fun i u _ => direction_norm A _ _,?_,F.block_bound A p S pos small fit,dp⟩
  · rintro i u _ _ ⟨a,rfl⟩
    simp only [axisAt,tangent,base_slide]
  · rintro i u _ _ ⟨a,rfl⟩
    exact F.height_slide ε i u a
  · intro i j
    exact (F.line i j).imp (fun l _ _ => Submodule.map_mono l)
      (fun l _ _ => Submodule.map_mono l)

  · intro i u hu
    exact Finset.sum_nonneg fun j _ => mul_nonneg
      (by linarith [hu.1 ⟨i,j⟩]) ((F.block i).pos j).le
  · intro i u hu
    have ax := (direction_axis A (F.base p S u) (F.inner i)).map (move (F.base p S u))
    rw [place,LieEquiv.apply_symm_apply] at ax
    exact ax
  · intro i u hu
    refine ⟨_,(W i).sub_mem ?_ ((W i).smul_mem _
      (direction_axis A (F.base p S u) (F.inner i)).mem),rfl⟩
    exact Submodule.sum_mem _ fun j _ => (W i).smul_mem _ (F.n_mem ⟨i,j⟩)

end Fan
end JSP1045.PinkGrowth
#print axioms JSP1045.PinkGrowth.Fan.steps
#print axioms JSP1045.PinkGrowth.Fan.common

