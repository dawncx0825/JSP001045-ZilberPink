import JSP1045.PinkPureDisk
import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.Slit

/-! Periodic functions of polynomial growth descend through exponential
coordinates. The logarithm on a slit is only used locally for analyticity.
A single principal branch supplies the polynomial depth bound. -/
noncomputable section
namespace JSP1045.PinkBridge.Disk
open OAI.AlgebraicGeometry.ZilberPink.PurePeriod
open Filter Topology Set
variable {κ : Type} [Fintype κ] [DecidableEq κ] (b : Finset κ)
  {ε : ℝ}

lemma shift_fibres (x y : κ → ℂ) (h : q b x = q b y) :
    ∃ a : κ → ℤ, x = y + shift b (fun j => a j) := by
  have k (i : κ) : ∃ n : ℤ, x i = y i + if i ∈ b then (n : ℂ) else 0 := by
    have eq := congrFun h i
    by_cases hi : i ∈ b
    · simp only [q,ite_eq_left hi,Complex.exp_eq_exp_iff_exists_int] at eq
      obtain ⟨n,he⟩ := eq
      refine ⟨n,?_⟩
      rw [ite_eq_left hi]
      rw [mul_comm (n : ℂ),← mul_add] at he
      exact (mul_right_inj' period_ne).mp he
    · refine ⟨0,?_⟩
      simpa only [q,ite_eq_right hi,add_zero] using eq
  choose a e using k
  exact ⟨a,funext fun i => by simpa [shift] using e i⟩

def liftAt (σ : κ → Bool) (z : κ → ℂ) (i : κ) : ℂ :=
  if i ∈ b then slitLog (σ i) (z i) else z i

lemma liftAt_an (σ : κ → Bool) (z : κ → ℂ) (hz : z ∈ slitSector b σ) :
    AnalyticAt ℂ (liftAt b σ) z := by
  apply analyticAt_pi_iff.mpr
  intro i
  have h := analyticAt_pi_iff.mp (show AnalyticAt ℂ id z from analyticAt_id) i
  by_cases hi : i ∈ b
  · simp only [liftAt,ite_eq_left hi]
    exact (analytic_slitLog (σ i) (hz i hi)).comp (f := fun y : κ → ℂ => y i) h
  · simp only [liftAt,ite_eq_right hi]
    exact h

lemma q_liftAt (σ : κ → Bool) (z : κ → ℂ) (hz : z ∈ away b) :
    q b (liftAt b σ z) = z := by
  funext i
  by_cases h : i ∈ b
  · simp only [q,liftAt,ite_eq_left h]
    exact exp_slitLog _ (hz i h)
  · simp [q,liftAt,h]

lemma unroll_depth (x : κ → ℂ) :
    Soft (𝓝[away b] x) (depth b) (unroll b) := by
  apply Soft.pi
  intro i
  by_cases hi : i ∈ b
  · have u : Soft (𝓝[away b] x) (depth b) (fun z => Complex.log (z i)) :=
      (Soft.self.add (Soft.const Real.pi)).of_le (.of_forall fun z =>
        (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add
          (by rw [Complex.log_re]; exact log_le_depth z hi) (by rw [Complex.log_im]; exact Complex.abs_arg_le_pi _)))
    simp only [unroll,ite_eq_left hi,div_eq_mul_inv]
    exact u.mul (Soft.const tau⁻¹)
  · simp only [unroll,ite_eq_right hi]
    exact Soft.of_tendsto (((continuous_apply i).tendsto x).mono_left nhdsWithin_le_nhds)

lemma fill {g : (κ → ℂ) → ℂ}
    (an : ∀ z ∈ box b ε ∩ away b, AnalyticAt ℂ g z)
    (gr : ∀ x ∈ box b ε, Soft (𝓝[away b] x) (depth b) g) :
    ∃ F : (κ → ℂ) → ℂ, (∀ x ∈ box b ε, AnalyticAt ℂ F x) ∧
      ∀ z ∈ box b ε ∩ away b, F z = g z := by
  refine ⟨through b g,fun x hx => through_an b ?_ (gr x hx),
    fun z hz => through_eq b (an z hz).continuousAt⟩
  filter_upwards [eventually_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds ((box_open b).mem_nhds hx)] with z hz hu
  exact an z ⟨hu,hz⟩

theorem extend {Γ : Type} (e : 0 < ε) (f : Γ → (κ → ℂ) → ℂ)
    (an : ∀ z ∈ zone b ε, ∀ i, AnalyticAt ℂ (f i) z)
    (per : ∀ z ∈ zone b ε, ∀ (a : κ → ℤ) i, f i (z + shift b (fun j => a j)) = f i z)
    (gr : ∀ i, Soft (principal (zone b ε)) (fun z => 2 + ‖z‖) (f i)) :
    ∃ F : Γ → (κ → ℂ) → ℂ,
      (∀ x ∈ Metric.closedBall 0 1, ∀ᶠ y in 𝓝 x, ∀ i, AnalyticAt ℂ (F i) y) ∧
      (∀ z ∈ zone b ε, ∀ i, F i (q b z) = f i z) := by
  let g (i : Γ) (z : κ → ℂ) := f i (unroll b z)
  have au (z : κ → ℂ) (hz : z ∈ box b ε ∩ away b) : unroll b z ∈ zone b ε :=
    (q_box b _).mp (by rw [q_unroll b z hz.2]; exact hz.1)
  have eq (z : κ → ℂ) (hz : z ∈ box b ε ∩ away b)
      (w : κ → ℂ) (hw : q b w = z) (i : Γ) : f i w = g i z := by
    obtain ⟨a,rfl⟩ := shift_fibres b w (unroll b z) (hw.trans (q_unroll b z hz.2).symm)
    exact per _ (au z hz) a i
  have analytic (i : Γ) : ∀ z ∈ box b ε ∩ away b, AnalyticAt ℂ (g i) z := by
    intro z hz
    obtain ⟨σ,hσ⟩ := exists_slitSector hz.2
    have hy := (q_box b _).mp (show q b (liftAt b σ z) ∈ box b ε from
      (q_liftAt b σ z hz.2).symm ▸ hz.1)
    apply ((an _ hy i).comp (f := liftAt b σ) (liftAt_an b σ z hσ)).congr
    filter_upwards [((box_open b).inter (isOpen_away b)).mem_nhds hz] with y h
    exact eq y h _ (q_liftAt b σ y h.2) i
  have growth (i : Γ) (x : κ → ℂ) (hx : x ∈ box b ε) :
      Soft (𝓝[away b] x) (depth b) (g i) := by
    apply (gr i).pull (p := unroll b) _ ((Soft.const 2).add (unroll_depth b x).norm)
    apply tendsto_principal.mpr
    filter_upwards [eventually_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds ((box_open b).mem_nhds hx)] with z hz hu
    exact au z ⟨hu,hz⟩
  choose F a c using fun i => fill b (analytic i) (growth i)
  refine ⟨F,fun x hx => ?_,fun z hz i => ?_⟩
  · filter_upwards [(box_open b).mem_nhds (box_mem b e x hx)] with y hy i
    exact a i y hy
  have p : q b z ∈ box b ε ∩ away b :=
    ⟨(q_box b _).mpr hz,fun j hj => by simp [q,hj,Complex.exp_ne_zero]⟩
  exact (c i _ p).trans (eq _ p z rfl i).symm

end JSP1045.PinkBridge.Disk
#print axioms JSP1045.PinkBridge.Disk.extend
