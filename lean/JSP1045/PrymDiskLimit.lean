import JSP1045.PrymDiskJoint

/-! The regular part of a family of periods varies continuously at zero.
The asymptotic logarithm may differ from the exact one by a convergent term. -/
noncomputable section
namespace JSP1045.Prym.Disk
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix Groups
open OAI.AlgebraicGeometry.ZilberPink HodgeMetric Transport
open Filter _root_.Topology
open scoped Matrix.Norms.Elementwise

variable {X : Type} [TopologicalSpace X] {n : Type} [DecidableEq n] [Fintype n]
    {r : ℝ} {P : X → ℂ → GL n ℂ} {T : GL n ℚ} {A : X → ℂ → Matrix n n ℂ}

structure Patch (P : X → ℂ → GL n ℂ) (A : X → ℂ → Matrix n n ℂ) (T : GL n ℚ)
    (r : ℝ) : Prop where
  ode : ∀ x, Equation (P x) (A x) T r
  cont : ∀ x z, ‖Puiseux.q z‖ < r → ContinuousAt (fun p : X × ℂ => P p.1 p.2) (x,z)

theorem Patch.limit (h : Patch P A T r) (y : X) :
    ∃ b : GL n ℂ, IsNilpotent (logTurn T) ∧ θ • (b.val * A y 0) = logTurn T * b.val ∧
    ∀ {α : Type} {l : Filter α} {x : α → X} {z : α → ℂ},
      Tendsto x l (𝓝 y) → Tendsto (fun i => Puiseux.q (z i)) l (𝓝 0) →
      Tendsto (fun i => waveUnit (logTurn T) (-(z i)) * P (x i) (z i)) l (𝓝 b) := by
  choose F nil res raw hol using fun x => (h.ode x).extend
  have pos := (h.ode y).pos
  refine ⟨F y 0,(nil y).map (algebraMap ℚ ℂ).mapMatrix,res y,?_⟩
  intro α l x z hx hz
  apply ((joint pos hol (punctured h.cont raw) y).tendsto.comp (hx.prodMk_nhds hz)).congr'
  filter_upwards [hz.norm.eventually (gt_mem_nhds (by simpa using pos : ‖(0:ℂ)‖ < r))]
    with i hi
  apply Units.ext
  change (F _ _).val = wave (logTurn T) (-(z i)) * (P (x i) (z i)).val
  rw [raw _ _ hi.le,← Matrix.mul_assoc,← wave_add,neg_add_cancel,wave_zero,one_mul]

theorem Patch.regular (h : Patch P A T r) {α : Type} {l : Filter α} {x : α → X}
    {y : X} {z u : α → ℂ} {k : ℂ} {W : α → GL n ℂ} (a : GL n ℂ)
    (hx : Tendsto x l (𝓝 y)) (hz : Tendsto (fun i => Puiseux.q (z i)) l (𝓝 0))
    (hu : Tendsto (fun i => z i - u i) l (𝓝 k))
    (e : ∀ᶠ i in l, a * W i = P (x i) (z i)) : Regular W u l := by
  obtain ⟨b,hn,_,f⟩ := h.limit y
  have t : Tendsto (fun i => waveUnit (logTurn T) (z i - u i)) l
      (𝓝 (waveUnit (logTurn T) k)) := by
    open scoped Matrix.Norms.Operator in
      apply Units.isOpenEmbedding_val.isEmbedding.tendsto_nhds_iff.mpr
    exact (analytic_wave _ _).continuousAt.tendsto.comp hu
  refine ⟨_,hn,a,_,(t.mul (f hx hz)).congr' ?_⟩
  filter_upwards [e] with i hi
  rw [mul_assoc _ a,hi,← mul_assoc]
  congr 1
  apply Units.ext
  change wave _ _ * wave _ _ = wave _ _
  rw [← wave_add,sub_add_eq_add_sub,add_neg_cancel,zero_sub]

end JSP1045.Prym.Disk
#print axioms JSP1045.Prym.Disk.Patch.limit
#print axioms JSP1045.Prym.Disk.Patch.regular
