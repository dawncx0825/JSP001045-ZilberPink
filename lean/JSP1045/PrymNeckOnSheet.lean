import JSP1045.PrymNeckSheets

/-! Compute the two signed limits without choosing a sheet in advance. -/
noncomputable section
set_option maxHeartbeats 240000
namespace JSP1045.Prym.Neck
open Set Filter Topology MeasureTheory
local notation "D" => ℂ × ℂ
variable {k a d y s u α : D → ℂ} {r R : ℝ}
local notation "ax" => fun x : ℝ => ((x:ℂ),(0:ℂ))

theorem Profile.on_sheet {ι : Type} [Fintype ι] {b c : ι → D → ℂ}
    (p : Profile (coeff (numerator k a d b c) u) R)
    (hr : 0 < r) (small : r ≤ R) (nk : k 0 ≠ 0)
    (hy : ContinuousOn (y ∘ ax) (Icc 0 r)) (hs : ContinuousOn (s ∘ ax) (Icc 0 r))
    (eq : ∀ x ∈ Icc 0 r, (y (ax x))^2 = (s (ax x))^2)
    (root : ∀ x ∈ Icc 0 r, (x:ℂ) = k (ax x) * y (ax x))
    (ha : ∀ x ∈ Icc 0 r, a (ax x) = s (ax x) * α (ax x)) :
    ∃ σ : ℂ, (σ = 1 ∨ σ = -1) ∧ (∀ x ∈ Icc 0 r, y (ax x) * σ = s (ax x)) ∧
      a 0 = 0 ∧ Tendsto (fun ε => value (regular (coeff (numerator k a d b c) u)) ε r)
        (𝓝[>] (0:ℝ)) (𝓝 (σ * lineValue (coeff α u) 0 r 0)) := by
  have z : ax 0 = (0:D) := by simp
  obtain ⟨σ,e,h⟩ := axis_choice (k := k ∘ ax) hr hy hs eq root
    (show k (ax 0) ≠ 0 by rw [z];exact nk)
  have q (x) (hx : x ∈ Icc 0 r) : k (ax x) * a (ax x) = (x:ℂ) * (σ * α (ax x)) := by
    have r' : y (ax x) * σ = s (ax x) := h x hx
    rw [ha x hx,← r',root x hx]
    ring
  have t := q 0 ⟨le_rfl,hr.le⟩
  rw [z,Complex.ofReal_zero,zero_mul,mul_eq_zero] at t
  have zero := t.resolve_left nk
  exact ⟨σ,e,h,zero,p.signed_limit zero hr small (fun x hx => q x (Ioc_subset_Icc_self hx))⟩

theorem chord_on_sheet {v w : ℂ} {f : D → ℂ}
    (hy : ContinuousOn (y ∘ chord v w 0) (Icc 0 1))
    (hs : ContinuousOn (s ∘ chord v w 0) (Icc 0 1))
    (eq : ∀ x ∈ Icc 0 1, (y (chord v w 0 x))^2 = (s (chord v w 0 x))^2)
    (nz : ∀ x ∈ Icc 0 1, y (chord v w 0 x) ≠ 0)
    (ha : ∀ x ∈ Icc 0 1, f (chord v w 0 x) =
      s (chord v w 0 x) * α (chord v w 0 x) / y (chord v w 0 x)) :
    ∃ σ : ℂ, (σ = 1 ∨ σ = -1) ∧ (∀ x ∈ Icc 0 1, y (chord v w 0 x) * σ = s (chord v w 0 x)) ∧
      lineValue (coeff f u) v w 0 = σ * lineValue (coeff α u) v w 0 := by
  obtain ⟨σ,e,h⟩ := sheet_choice isPreconnected_Icc (Set.nonempty_Icc.mpr zero_le_one)
    (hy) hs eq nz
  refine ⟨σ,e,h,signed_line ?_⟩
  intro x hx
  have k' : y (chord v w 0 x) * σ = s (chord v w 0 x) := h x hx
  rw [ha x hx,← k',div_eq_iff (nz x hx)]
  ring

end JSP1045.Prym.Neck
#print axioms JSP1045.Prym.Neck.Profile.on_sheet
#print axioms JSP1045.Prym.Neck.chord_on_sheet
