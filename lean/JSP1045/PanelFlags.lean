import JSP1045.PanelGauge
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.HorizontalFlags
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Shrinking

/-! Principal-open normalization of the de Rham filtration. The determinant
expansion picks an algebraic column of each prescribed degree, even at a
non-rational anchor. -/
noncomputable section
namespace JSP1045.PanelGauge

open Matrix Module
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
open OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation

variable {H : Hall} {n : Type} [Fintype n] [DecidableEq n]

private theorem pick_columns {B : Matrix n n ℂ} (hb : IsUnit B)
    {M : n → Matrix n n ℂ} (hm : ∀ i, B.col i ∈ (M i).mulVecLin.range) :
    ∃ k : n → n, (Matrix.of fun a i => M i a (k i)).det ≠ 0 := by
  choose u hu using hm
  let f := (detRowAlternating : (n → ℂ) [⋀^n]→ₗ[ℂ] ℂ).toMultilinearMap
  have hb' : f Bᵀ ≠ 0 := by
    change Bᵀ.det ≠ 0
    rw [det_transpose]
    exact ((isUnit_iff_isUnit_det _).mp hb).ne_zero
  have he : (fun i => ∑ j, u i j • (M i).col j) = Bᵀ := by
    funext i
    change _ = B.col i
    rw [← hu i,mulVecLin_apply,mulVec_eq_sum]
    simp only [op_smul_eq_smul]
    rfl
  by_contra! h
  apply hb'
  rw [← he, f.map_sum (α := fun _ => n) (fun i j => u i j • (M i).col j)]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [f.map_smul_univ (fun i => u i (k i)) (fun i => (M i).col (k i))]
  change _ • (Matrix.of fun a i => M i a (k i))ᵀ.det = 0
  rw [det_transpose,h,smul_zero]

variable {V : Panel 2 H n}

set_option maxHeartbeats 600000 in
theorem exists_local_frame (hv : V.Sound) (s : H.Mark) :
    ∃ (d : n → ℤ) (A : Matrix n n H.A), H.eval s A.det ≠ 0 ∧
      ∀ t, H.eval t A.det ≠ 0 →
        (V.fiber t).F = push ((V.P t).val * A.map (H.eval t)) (std d) := by
  choose r hr using hv.alg
  obtain ⟨d,B,hB⟩ := exists_shows (F := (V.fiber s).F)
    ⟨(V.fiber s).opposed.antiF,(V.fiber s).opposed.botF,(V.fiber s).opposed.topF⟩
  let M (t : H.Mark) (i : n) := (V.P t).val * (r (d i)).map (H.eval t)
  have hM (i : n) : B.col i ∈ (M s i).mulVecLin.range := by
    have h := hB.column i
    rw [(hr _).flag] at h
    exact h
  obtain ⟨k,hk⟩ := pick_columns hB.unit hM
  let A := Matrix.of fun a i => r (d i) a (k i)
  let T (t : H.Mark) := (V.P t).val * A.map (H.eval t)
  have eq (t : H.Mark) (i : n) : (T t).col i = (M t i).col (k i) := by
    simp only [T,M,col_mul_eq_mulVec_col]
    rfl
  refine ⟨d,A,?_,?_⟩
  · have e : (Matrix.of fun a i => M s i a (k i)) = T s := by
      ext a i
      exact congrFun (eq s i).symm a
    rw [e] at hk
    intro hz
    apply hk
    rw [det_mul,show (A.map (H.eval s)).det = 0 from ((H.eval s).map_det A).symm.trans hz,mul_zero]
  intro t ht
  have ht' : IsUnit (T t) := by
    refine (V.P t).isUnit.mul ((isUnit_iff_isUnit_det _).mpr ?_)
    rw [RingHom.map_det] at ht
    exact isUnit_iff_ne_zero.mpr ht
  have hin : push (T t) (std d) ≤ (V.fiber t).F := by
    apply push_le.mpr
    apply (maps_std_left (V.fiber t).opposed.antiF).mpr
    intro i
    rw [(hr _).flag,eq,← mulVec_single_one]
    exact ⟨_,rfl⟩
  funext i
  symm
  refine Submodule.eq_of_le_of_finrank_le (hin i) ?_
  rw [hv.rank_F i t s, ← hB.eq]
  have eqr (R : Matrix n n ℂ) (h : IsUnit R) :
      finrank ℂ (push R (std d) i) = finrank ℂ (std d i) :=
    (Submodule.equivMapOfInjective R.mulVecLin (mulVec_injective_of_isUnit h) (std d i)).finrank_eq.symm
  exact (eqr B hB.unit).le.trans (eqr _ ht').ge

theorem frame [GeometricPeriods.Tin] (hv : V.Sound) (s : H.Mark) :
    ∃ (K : Hall) (u : Pass K H) (r : H.A) (D : GL n K.A) (d : n → ℤ),
      u.Inlet r ∧ u.lift K.zero = s ∧
      ∀ t, ((V.pull u).fiber t).F =
        push (((V.pull u).P t).val * D.val.map (K.eval t)) (std d) := by
  obtain ⟨d,A,ha,h⟩ := exists_local_frame hv s
  obtain ⟨K,u,hi,hu⟩ := Pass.inlet_mark s A.det ha
  have he : IsUnit (A.map u.ψ) := by
    apply (isUnit_iff_isUnit_det _).mpr
    have hy := hi.unit
    rw [RingHom.map_det] at hy
    exact hy
  refine ⟨K,u,A.det,he.unit,d,hi,hu,fun t => ?_⟩
  change (V.fiber (u.lift t)).F =
    push ((V.P (u.lift t)).val * (A.map u.ψ).map (K.eval t)) (std d)
  rw [u.eval_matrix]
  apply h
  rw [u.eval_lift]
  exact (hi.unit.map (K.eval t)).ne_zero

end JSP1045.PanelGauge
#print axioms JSP1045.PanelGauge.exists_local_frame
#print axioms JSP1045.PanelGauge.frame
