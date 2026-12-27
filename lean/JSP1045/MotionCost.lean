import JSP1045.ShortArcs

/-! Short variation controls any positive function with a local relative
Lipschitz bound. No differentiability of the path is used. -/
noncomputable section
namespace JSP1045.PanelGrowth

open Set _root_.Topology Filter
open scoped unitInterval

variable {T : Type} [TopologicalSpace T] {J : Type} [Fintype J]

def LocalMotion (F : T → ℝ) (f : T → J → ℝ) (s : T) (K : ℝ) : Prop :=
  ∃ U ∈ 𝓝 s, ∀ a ∈ U, ∀ b ∈ U,
    |F b - F a| ≤ K * F s * ∑ j, |f b j - f a j|

theorem motion_cost {F : T → ℝ} (cf : Continuous F) (pos : ∀ x, 0 ≤ F x)
    {f : T → J → ℝ} {p : I → T} (cp : Continuous p)
    {K R : ℝ} (hk : 0 ≤ K) (small : K * R ≤ 1 / 2)
    (hv : Variation (f ∘ p) R) (loc : ∀ t, LocalMotion F f (p t) K) :
    F (p 0) ≤ 2 * F (p 1) := by
  obtain ⟨a,_,ha⟩ := isCompact_univ.exists_isMaxOn univ_nonempty (cf.comp cp).continuousOn
  have mx (z) : F (p z) ≤ F (p a) := ha (mem_univ z)
  let y (t : I) := max a t
  have cy : Continuous y := continuous_const.max continuous_id
  have my : Monotone y := fun _ _ h => max_le_max le_rfl h
  choose V hV h using loc
  let U (s : I) := (p ∘ y) ⁻¹' interior (V (y s))
  have ho (s) : IsOpen (U s) := isOpen_interior.preimage (cp.comp cy)
  have hs (s) : s ∈ U s := mem_interior_iff_mem_nhds.mpr (hV (y s))
  obtain ⟨t,h0,ht,⟨n,hn⟩,hU⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    ho (fun s _ => Set.mem_iUnion.mpr ⟨s,hs s⟩)
  let u := y ∘ t
  have e0 : u 0 = a := by simp [u,y,h0]
  have e1 : u n = 1 := by simp [u,y,hn n le_rfl]; exact le_top
  have e : F (p a) - F (p 1) ≤ K * F (p a) * R := by
    calc
      _ = ∑ i ∈ Finset.range n, (F (p (u i)) - F (p (u (i+1)))) := by
        rw [Finset.sum_range_sub' (fun i => F (p (u i))),e0,e1]
      _ ≤ K * F (p a) * ∑ i ∈ Finset.range n, ∑ j, |f (p (u (i+1))) j - f (p (u i)) j| := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        obtain ⟨s,hs⟩ := hU i
        have hl : p (u i) ∈ V (y s) := interior_subset
          (hs (left_mem_Icc.mpr (ht i.le_succ)))
        have hr : p (u (i+1)) ∈ V (y s) := interior_subset
          (hs (right_mem_Icc.mpr (ht i.le_succ)))
        exact (le_abs_self _).trans ((abs_sub_comm ..).le.trans
          ((h _ _ hl _ hr).trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (mx _) hk) (Finset.sum_nonneg (fun _ _ => abs_nonneg _)))))
      _ ≤ _ := mul_le_mul_of_nonneg_left (hv n u (my.comp ht)) (mul_nonneg hk (pos _))
  have l := mul_le_mul_of_nonneg_right small (pos (p a))
  linarith [mx 0]

end JSP1045.PanelGrowth
#print axioms JSP1045.PanelGrowth.motion_cost
