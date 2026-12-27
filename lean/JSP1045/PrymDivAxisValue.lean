import JSP1045.PrymDivTensorMark
import JSP1045.PrymDivMeroLimit
import JSP1045.PrymFocusSelect

/-! Remove the logarithmic wave on a vector whose entries are
sublinear even after multiplication by any power of the logarithm. -/
noncomputable section
set_option maxHeartbeats 170000
namespace JSP1045.Prym.Graph
open Matrix OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Groups IteratedPeriods
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients HodgeMetric Tangent
open Filter _root_.Topology Lattice.Chart
open scoped Matrix.Norms.Elementwise
variable {I : Type} {F : Filter I} {n m : Type} [DecidableEq n] [Fintype n] [Fintype m]
    {t z : I → ℂ} {v : I → n → ℂ}

def Small (F : Filter I) (t z : I → ℂ) (v : I → n → ℂ) :=
  ∀ k : ℕ, Tendsto (fun i => (t i * (z i)^k) • v i) F (𝓝 0)

lemma matrix_limit {M : I → Matrix m n ℂ} {A : Matrix m n ℂ} {x : n → ℂ}
    (s : Tendsto M F (𝓝 A)) (h : Tendsto v F (𝓝 x)) :
    Tendsto (fun i => M i *ᵥ v i) F (𝓝 (A *ᵥ x)) := by
  apply tendsto_pi_nhds.mpr
  intro j
  simp only [mulVec,dotProduct]
  apply tendsto_finsetSum
  intro k _
  have c : Continuous (fun B : Matrix m n ℂ => B j k) := continuous_id.matrix_elem j k
  exact ((c.tendsto A).comp s).mul (tendsto_pi_nhds.mp h k)

lemma Small.map (h : Small F t z v) (D : Matrix m n ℂ) : Small F t z (fun i => D *ᵥ v i) := by
  intro k
  have e := matrix_limit (M := fun _ => D) tendsto_const_nhds (h k)
  simp only [mulVec_zero,mulVec_smul] at e
  exact e

theorem Small.wave_zero (h : Small F t z v) {N : Matrix n n ℂ} (nil : IsNilpotent N) :
    Tendsto (fun i => t i • (wave N (z i) *ᵥ v i)) F (𝓝 0) := by
  obtain ⟨k,hk⟩ := nil
  have exp (u : ℂ) : wave N u =
      ∑ j ∈ Finset.range k, ((j.factorial:ℂ)⁻¹ * u^j) • N^j := by
    rw [wave,Grid.exp_of_pow_zero ℂ (show (u • N)^k = 0 by rw [smul_pow,hk,smul_zero])]
    simp_rw [smul_pow,smul_smul]
  let e (j : ℕ) (i : I) := (j.factorial:ℂ)⁻¹ • ((t i * (z i)^j) • (N^j *ᵥ v i))
  have he (j) : Tendsto (e j) F (𝓝 0) := by
    simpa only [e,smul_zero] using ((h.map (N^j)) j).const_smul (j.factorial:ℂ)⁻¹
  have p : Tendsto (fun i => ∑ j ∈ Finset.range k, e j i) F (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum (Finset.range k) (fun j _ => he j)
  apply p.congr'
  filter_upwards with i
  rw [exp,Matrix.sum_mulVec,Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_mulVec]
  simp only [e,← mul_smul,mul_left_comm ((j.factorial:ℂ)⁻¹)]

theorem Small.remove (P : I → GL n ℂ) (x : I → n → ℂ)
    (h : Small F t z (fun i => (P i).val *ᵥ x i))
    {N : Matrix n n ℂ} (nil : IsNilpotent N) (U C : GL n ℂ)
    (lim : Tendsto (fun i => waveUnit N (z i) * U * P i) F (𝓝 C)) :
    Tendsto (fun i => t i • x i) F (𝓝 0) := by
  let M := fun i => waveUnit N (z i) * U * P i
  have rev : Tendsto (fun i => ((M i)⁻¹).val) F (𝓝 (C⁻¹).val) :=
    (Units.continuous_val.tendsto _).comp (show Tendsto M F (𝓝 C) from lim).inv
  have p := matrix_limit rev ((h.map U.val).wave_zero nil)
  rw [mulVec_zero] at p
  apply p.congr
  intro i
  have eq : wave N (z i) *ᵥ U.val *ᵥ (P i).val *ᵥ x i = (M i).val *ᵥ x i := by
    rw [mulVec_mulVec,mulVec_mulVec]
    rfl
  rw [eq,mulVec_smul,mulVec_mulVec,Units.inv_mul,one_mulVec]

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.Small.remove
end

/-! Specialize a de Rham coordinate along a selected radial slice.
A sublinear bound on the measured periods suffices. -/
noncomputable section
set_option maxHeartbeats 230000
namespace JSP1045.Prym.Graph
open Matrix Filter Topology Function
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Groups
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients HodgeMetric
open Lattice.Chart Disk
open scoped Matrix.Norms.Elementwise

variable {S : Hall} {b : CurveInduction S} [Fintype b.ι]
    {x : b.Y.Pt} {n : Type} [DecidableEq n] [Fintype n]
    {I : Type} {F : Filter I} [F.NeBot] {t z : I → ℂ}

def ratios (b : CurveInduction S) (x : b.Y.Pt) (u : n → b.Y.A) (d : b.Y.A)
    (t : ℂ) : n → ℂ := fun k => axis b x t (u k) / axis b x t d

theorem regular_column (hx : x b.t = 0) (t0 : Tendsto t F (𝓝[≠] 0))
    {u : n → b.Y.A} {d : b.Y.A}
    (a : n → ℂ)
    (pick : ∀ j c, Tendsto (fun w => axis b x w (u j) / axis b x w d) (𝓝[≠] 0) (𝓝 c) →
      a j = c)
    (s : Tendsto (fun i => t i • ratios b x u d (t i)) F (𝓝 0)) :
    Tendsto (ratios b x u d) (𝓝[≠] 0) (𝓝 a) := by
  apply tendsto_pi_nhds.mpr
  intro j
  obtain ⟨c,hc⟩ := no_pole ((axis_hol hx (u j)).meromorphicAt.div
    (axis_hol hx d).meromorphicAt) t0 ((tendsto_pi_nhds.mp s) j)
  rw [pick j c hc]
  exact hc

theorem dewave_column (hx : x b.t = 0) (t0 : Tendsto t F (𝓝[≠] 0))
    {u : n → b.Y.A} {d : b.Y.A}
    (a : n → ℂ)
    (pick : ∀ j c, Tendsto (fun w => axis b x w (u j) / axis b x w d) (𝓝[≠] 0) (𝓝 c) →
      a j = c)
    (P : I → GL n ℂ) (N : Matrix n n ℂ) (U C : GL n ℂ)
    (nil : IsNilpotent N)
    (lim : Tendsto (fun i => waveUnit N (z i) * U * P i) F (𝓝 C))
    (slow : Small F t z (fun i => (P i).val *ᵥ (ratios b x u d (t i)))) :
    Tendsto (fun i => (waveUnit N (z i) * U).val *ᵥ
      ((P i).val *ᵥ (ratios b x u d (t i)))) F (𝓝 (C.val *ᵥ a)) := by
  have s := Small.remove P (ratios b x u d ∘ t) slow nil U C lim
  have e := regular_column hx t0 a pick s
  apply (matrix_limit ((Units.continuous_val.tendsto _).comp lim) (e.comp t0)).congr'
  filter_upwards with i
  rw [mulVec_mulVec]
  rfl

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.dewave_column
end

