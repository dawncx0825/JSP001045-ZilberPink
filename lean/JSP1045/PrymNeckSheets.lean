import JSP1045.PrymNeckSigned
import Mathlib.Topology.Connected.TotallyDisconnected

/-! Recover the sheet on a connected interval from the square-root
equation. A retained half may start at a zero of the square root. -/
noncomputable section
set_option maxHeartbeats 185000
namespace JSP1045.Prym.Neck
open Set Filter Topology
variable {y s k : ℝ → ℂ} {r : ℝ}

theorem sheet_choice {J : Set ℝ} (conn : IsPreconnected J) (ne : J.Nonempty)
    (hy : ContinuousOn y J) (hs : ContinuousOn s J)
    (eq : ∀ x ∈ J, (y x)^2 = (s x)^2) (nz : ∀ x ∈ J, y x ≠ 0) :
    ∃ σ : ℂ, (σ = 1 ∨ σ = -1) ∧ ∀ x ∈ J, y x * σ = s x := by
  let f := fun x => s x / y x
  have c : ContinuousOn f J := hs.div hy nz
  have u : MapsTo f J ({1,-1} : Set ℂ) := by
    intro x hx
    change s x / y x = 1 ∨ s x / y x = -1
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (eq x hx).symm with a|a
    · left
      rw [a,div_self (nz x hx)]
    · right
      rw [a,neg_div,div_self (nz x hx)]
  obtain ⟨t,ht⟩ := ne
  have dis : IsDiscrete ({1,-1} : Set ℂ) :=
    ((finite_singleton _).insert _).isDiscrete
  refine ⟨f t,u ht,fun x hx => ?_⟩
  rw [conn.constant_of_mapsTo dis c u ht hx]
  exact mul_div_cancel₀ _ (nz x hx)

theorem axis_choice (hr : 0 < r) (hy : ContinuousOn y (Icc 0 r))
    (hs : ContinuousOn s (Icc 0 r))
    (eq : ∀ x ∈ Icc 0 r, (y x)^2 = (s x)^2)
    (root : ∀ x ∈ Icc 0 r, (x:ℂ) = k x * y x)
    (nk : k 0 ≠ 0) :
    ∃ σ : ℂ, (σ = 1 ∨ σ = -1) ∧ ∀ x ∈ Icc 0 r, y x * σ = s x := by
  have sub : Ioc (0:ℝ) r ⊆ Icc 0 r := Ioc_subset_Icc_self
  have nz (x : ℝ) (hx : x ∈ Ioc 0 r) : y x ≠ 0 := by
    intro z
    have h := root x (sub hx)
    rw [z,mul_zero] at h
    exact Complex.ofReal_ne_zero.mpr hx.1.ne' h
  obtain ⟨σ,e,h⟩ := sheet_choice isPreconnected_Ioc ⟨r,hr,le_rfl⟩
    (hy.mono sub) (hs.mono sub) (fun x hx => eq x (sub hx)) nz
  refine ⟨σ,e,fun x hx => ?_⟩
  rcases hx.1.eq_or_lt with a|a
  · subst x
    have z := root 0 hx
    rw [Complex.ofReal_zero,eq_comm,mul_eq_zero] at z
    have d := z.resolve_left nk
    rw [d,zero_mul]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (eq 0 hx).symm with b|b <;> simp [b,d]
  exact h x ⟨a,hx.2⟩

end JSP1045.Prym.Neck
#print axioms JSP1045.Prym.Neck.axis_choice
