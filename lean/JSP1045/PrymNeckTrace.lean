import JSP1045.PrymNeckOnSheet

/-! Pass from a central-fibre germ to uniform statements on all
sufficiently short ordinary and radial arcs. -/
noncomputable section
set_option maxHeartbeats 245000
namespace JSP1045.Prym.Neck
open Set Filter Topology Metric
local notation "D" => ℂ × ℂ
local notation "ax" => fun x : ℝ => ((x:ℂ),(0:ℂ))
variable {R r : ℝ} {a b : ℂ} {y s n α k : D → ℂ}

lemma axis_ball (hr : r < R) {x : ℝ} (hx : x ∈ Icc 0 r) :
    ax x ∈ ball (0:D) R := by
  rw [mem_ball_zero_iff]
  simpa [Prod.norm_def,abs_of_nonneg hx.1,max_eq_left hx.1] using hx.2.trans_lt hr

structure CentralDisk (y s n α : D → ℂ) (R : ℝ) : Prop where
  cy : ContinuousOn y (ball 0 R)
  cs : ContinuousOn s (ball 0 R)
  rel : ∀ z ∈ ball (0:D) R, z.2 = 0 → (y z)^2 = (s z)^2 ∧ n z = s z * α z

lemma central_disks (hy : AnalyticAt ℂ y 0) (hs : AnalyticAt ℂ s 0)
    (e : ∀ᶠ z in 𝓝 (0:D), z.2 = 0 → (y z)^2 = (s z)^2 ∧ n z = s z * α z) :
    ∀ᶠ R in 𝓝[>] (0:ℝ), CentralDisk y s n α R := by
  obtain ⟨δ,hδ,m⟩ := Metric.mem_nhds_iff.mp
    (hy.eventually_analyticAt.and (hs.eventually_analyticAt.and e))
  filter_upwards [(eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds] with R hR
  exact ⟨fun _ hz => (m (ball_subset_ball hR.le hz)).1.continuousAt.continuousWithinAt,
    fun _ hz => (m (ball_subset_ball hR.le hz)).2.1.continuousAt.continuousWithinAt,
    fun _ hz => (m (ball_subset_ball hR.le hz)).2.2⟩

theorem CentralDisk.axis (d : CentralDisk y s n α R) (hr : r < R)
    (root : ∀ z ∈ ball (0:D) R, z.1 - z.2 = k z * y z) :
    ContinuousOn (y ∘ ax) (Icc 0 r) ∧ ContinuousOn (s ∘ ax) (Icc 0 r) ∧
    (∀ x ∈ Icc 0 r, (y (ax x))^2 = (s (ax x))^2) ∧
    (∀ x ∈ Icc 0 r, (x:ℂ) = k (ax x) * y (ax x)) ∧
    (∀ x ∈ Icc 0 r, n (ax x) = s (ax x) * α (ax x)) := by
  have c : Continuous ax := Complex.continuous_ofReal.prodMk continuous_const
  have m : MapsTo ax (Icc 0 r) (ball (0:D) R) := fun _ h => axis_ball hr h
  exact ⟨d.cy.comp c.continuousOn m,d.cs.comp c.continuousOn m,
    fun _ hx => (d.rel _ (m hx) rfl).1,fun x hx => by simpa using root _ (m hx),
    fun _ hx => (d.rel _ (m hx) rfl).2⟩

theorem CentralDisk.line (d : CentralDisk y s n α R) (ha : ‖a‖ < R) (hb : ‖b‖ < R)
    (nz : ∀ z ∈ ball (0:D) R, y z ≠ 0) {v : D → ℂ}
    (form : ∀ z : D, z.2 = 0 → v z = n z / y z) :
    ContinuousOn (y ∘ chord a b 0) (Icc 0 1) ∧ ContinuousOn (s ∘ chord a b 0) (Icc 0 1) ∧
    (∀ x ∈ Icc 0 1, (y (chord a b 0 x))^2 = (s (chord a b 0 x))^2) ∧
    (∀ x ∈ Icc 0 1, y (chord a b 0 x) ≠ 0) ∧
    (∀ x ∈ Icc 0 1, v (chord a b 0 x) =
      s (chord a b 0 x) * α (chord a b 0 x) / y (chord a b 0 x)) := by
  have z : ‖(0:ℂ)‖ < R := by rw [norm_zero];exact (norm_nonneg _).trans_lt ha
  have m : MapsTo (chord a b 0) (Icc 0 1) (ball (0:D) R) := fun _ h => chord_in ha hb z h
  have c := (chord_cont a b 0).continuousOn (s := Icc 0 1)
  exact ⟨d.cy.comp c m,d.cs.comp c m,fun _ hx => (d.rel _ (m hx) rfl).1,
    fun _ hx => nz _ (m hx),fun x hx => by rw [form _ rfl,(d.rel _ (m hx) rfl).2]⟩

end JSP1045.Prym.Neck
#print axioms JSP1045.Prym.Neck.CentralDisk.axis
#print axioms JSP1045.Prym.Neck.CentralDisk.line
