import JSP1045.PrymGraphGeneric
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.HorizontalFlags
import OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds.Operations

/-! Pass countable-valued rigidity and the Hodge condition from the generic
locus to all markings. -/
noncomputable section
set_option maxHeartbeats 350000
namespace JSP1045.Prym.Graph
open Set Filter Topology Function Metric Matrix OAI.NumberTheory.Transcendence
open Groups PeriodBounds.MarkedSystems
variable {T : Hall} {D : Type} [MetricSpace D]

theorem global_const {F : T.Mark → D} (c : Continuous F)
    {A : Set D} (ha : A.Countable) (g : ∀ s, Injective (T.eval s) → F s ∈ A)
    (s t : T.Mark) : F s = F t := by
  suffices IsLocallyConstant F from this.apply_eq_of_preconnectedSpace _ _
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro w
  obtain ⟨n,u,p,h,e⟩ := exists_portal w
  let x := view u w
  obtain ⟨r,hr,gl⟩ := Metric.mem_nhds_iff.mp h.glass.eventually
  have near : ∀ᶠ s in 𝓝 w, p (view u s) = s ∧ dist (view u s) x < r/6 := by
    have a := h.target
    rw [e] at a
    exact a.and ((continuous_view u).continuousAt.eventually (ball_mem_nhds _ (by positivity : 0 < r/6)))
  obtain ⟨a,ia,ea,da⟩ := ((mem_closure_iff_frequently.mp (T.dense_loc_injective w)).and_eventually near).exists
  have eq (b : T.Mark) (eb : p (view u b) = b) (db : dist (view u b) x < r/6) : F a = F b := by
    let l (z : ℂ) := view u a + z • (view u b - view u a)
    have z0 : (p ∘ l) 0 = a := by simp [l,ea]
    have z1 : (p ∘ l) 1 = b := by simp [l,eb]
    have an (z : ℂ) (hz : z ∈ ball 0 2) : Glass (p ∘ l) z := by
      apply Glass.comp _ (by unfold l; fun_prop)
      apply gl
      have norm : ‖z‖ < 2 := mem_ball_zero_iff.mp hz
      have k : dist (l z) (view u a) = ‖z‖ * dist (view u b) (view u a) := by
        unfold l
        rw [dist_eq_norm,
          add_sub_cancel_left,norm_smul,← dist_eq_norm]
      have y := dist_triangle_right (view u b) (view u a) x
      have j := dist_triangle (l z) (view u a) x
      rw [k] at j
      change dist (l z) x < r
      linarith [mul_le_mul_of_nonneg_right norm.le (dist_nonneg (x := view u b) (y := view u a))]
    simpa only [z0,z1] using disk_const (by norm_num : (1 : ℝ) < 2) an
      (by rw [z0];exact ia) c ha g
  filter_upwards [near] with b hb
  exact (eq b hb.1 hb.2).symm.trans (eq w e (by change dist x x < _;rw [dist_self];positivity))

theorem all_hodge {n : Type} [Fintype n] [DecidableEq n] {X : Panel 2 T n}
    (h : X.Sound) {S : Submodule ℂ (n → ℂ)}
    (g : ∀ s, Injective (T.eval s) → (X.fiber s).IsSub S) (s : T.Mark) :
    (X.fiber s).IsSub S := by
  obtain ⟨a,ia⟩ := T.dense_loc_injective.nonempty
  refine MHS.isSub_iff.mpr ⟨(g a ia).defined,?_⟩
  intro z v hv
  have c := (Units.continuous_val.comp (h.horizontal.continuous_action z)).matrix_mulVec
    (continuous_const (y := v))
  refine closure_minimal ?_ (S.closed_of_finiteDimensional.preimage c) (T.dense_loc_injective s)
  exact fun t ht => (g t ht).stable z hv

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.global_const
#print axioms JSP1045.Prym.Graph.all_hodge
