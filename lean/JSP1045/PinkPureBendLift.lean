import JSP1045.PinkPureBendAverage
import JSP1045.PinkPureRealize

/-! Uniform real lifts of all the imaginary words of a fan. -/
noncomputable section
namespace JSP1045.PinkGrowth
open OAI.AlgebraicGeometry.ZilberPink Pink PointedDomain PurePeriod
open OAI.NumberTheory.Transcendence Groups Matrix Set Module Filter Topology
open JSP1045.PinkBridge.PolarPlane
attribute [local instance 100] LieRing.ofAssociativeRing
open scoped Matrix.Norms.Operator

variable {m : PointedDomain} {ι I α : Type} [Fintype ι] [Fintype I] [Fintype α]
    {b : LieFrame m.P ι} {K : m.Level}
    {W : I → Plane m.P}

namespace Fan
variable (F : Fan b K W) (A : AtHodge (m.h m.pt)) (p : m.Prime)
    (S : Side m α) (ε : ℝ)

def exactAxis (u : F.Input α) : RealLie m.P :=
  ∑ i, F.height ε i u • F.tangent A p S i u

lemma centered (u : F.Input α) :
    Center (F.height ε) (F.axisAt A p S) Finset.univ u =
      move (F.base p S u) (F.exactAxis A p S ε u) := by
  simp only [Center,exactAxis,axisAt,map_sum,map_smul]

lemma sum_deviation (u : F.Input α) :
    move (F.base p S u) (imWord F.n u - F.exactAxis A p S ε u) =
      ∑ i, F.deviation A p S ε i u := by
  have h : imWord F.n u = ∑ i, F.total i u := by
    rw [imWord,Fintype.sum_sigma]
    rfl
  rw [h,exactAxis,← Finset.sum_sub_distrib,map_sum]
  rfl


lemma axis_cont :
    ContinuousOn (fun u => A.J (F.exactAxis A p S ε u)) (area F.Idx α ε) := by
  simp only [exactAxis,map_sum,map_smul]
  refine continuousOn_finsetSum _ fun i _ =>
    (F.height_cont ε i).continuousOn.smul ?_
  exact (direction_fixed A (F.inner i)).comp_continuousOn (F.base_cont p S ε)

lemma axis_slide (u : F.Input α) (a : F.Idx → ℝ) :
    F.exactAxis A p S ε (u + slide α a) = F.exactAxis A p S ε u := by
  simp only [exactAxis,tangent,base_slide,height_slide]

lemma comm (u : F.Input α) (j : F.Idx) :
    ⁅F.exactAxis A p S ε u,F.n j⁆ = 0 := by
  rw [exactAxis,sum_lie]
  apply Finset.sum_eq_zero
  intro i _
  have h := (direction_axis A (F.base p S u) (F.inner i)).mem
  rw [smul_lie]
  apply smul_eq_zero_of_right
  rcases F.line i j.1 with a|a
  · exact (F.inner _).1 _ (a h) _ (F.n_mem _)
  exact (F.inner _).1 _ h _ (a (F.n_mem _))

lemma moderate : Moderate (area F.Idx α ε) (fun u => 2 + ‖u‖) (F.base p S) := by
  have c := isCompact_closedBall (0 : α → ℂ) 2
  have d : MapsTo (fun u : F.Input α => u ∘ Sum.inr) (area F.Idx α ε)
      (Metric.closedBall 0 2) := by
    intro u hu
    rw [Metric.mem_closedBall,dist_zero_right]
    exact hu.2.le

  have u := (continuous_subtype_val.comp_continuousOn S.cont)
  have l := on_compact_soft (β := fun u : F.Input α => 2 + ‖u‖) c (m.P.continuous_mat.comp_continuousOn u) d
  have r := on_compact_soft (β := fun u : F.Input α => 2 + ‖u‖) c (m.P.continuous_mat.comp_continuousOn u.inv) d
  exact ⟨l,r⟩

lemma shift_product {q : m.P.pts ℝ} {u : F.Input α}
    (hq : ∃ k ∈ (m.h m.pt).dawn,
      q.val = m.P.ex (Complex.I • (Center (F.height ε) (F.axisAt A p S) Finset.univ u).val) * k) :
    ∃ k ∈ (m.h m.pt).dawn, (F.base p S u * q).val =
      m.P.ex (Complex.I • (F.exactAxis A p S ε u).val) * (S.s (u ∘ Sum.inr)).val * k := by
  obtain ⟨k,hk,eq⟩ := hq
  rw [F.centered A p S ε] at eq
  let g := F.base p S u
  let y := F.exactAxis A p S ε u
  refine ⟨k,hk,?_⟩
  change q.val = m.P.ex (Complex.I • m.P.ad g.val⁻¹ y.val) * k at eq
  change g.val * q.val = m.P.ex (Complex.I • y.val) * g.val * k
  rw [eq,← map_smul,m.P.ex_ad,inv_inv,← mul_assoc,← mul_assoc,mul_inv_cancel_left]


theorem lift [Nonempty m.P.n] {ρ δ : ℝ} (adj : Adjustable A ρ) (dp : 0 < δ)
    (err : Fintype.card I * δ < ρ)
    (fit : ∀ w, ∀ i, Fits A p (F.inner i) (F.block i) δ (S.s w)) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ G : F.Input α → m.moves, RealLift F.n S.s G ε := by
  obtain ⟨ε,ep,s⟩ := F.small_cap A dp
  obtain ⟨q,c,d,t,hq⟩ := (F.steps A p S ep s dp.le fit).product Finset.univ
  obtain ⟨H,pos⟩ := F.common A
  have md := (F.moderate p S ε).prod t
  refine ⟨ε,ep,Adjustable.realize A adj p S F.n_comm H pos
    (fun u => F.base p S u * q u) (F.exactAxis A p S ε)
    ((F.base_cont p S ε).mul c) (F.axis_cont A p S ε) ?_ ?_
    (fun u _ => F.axis_slide A p S ε u)
    (fun u hu => F.shift_product A p S ε (hq u hu).congr)
    (fun u _ => F.comm A p S ε u) ?_ md.left md.right⟩
  · intro u hu
    exact m.moves.mul_mem (S.s (u ∘ Sum.inr)).property (p.peak_warm_le (hq u hu).warm)
  · intro u hu a
    rw [F.base_slide,d u hu _ ⟨a,rfl⟩]
  · intro u hu
    rw [move_prod,F.sum_deviation]
    exact lt_of_le_of_lt (hq u hu).err err

end Fan
end JSP1045.PinkGrowth
#print axioms JSP1045.PinkGrowth.Fan.lift
