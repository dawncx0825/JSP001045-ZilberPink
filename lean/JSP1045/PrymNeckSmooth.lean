import JSP1045.PrymNeckHalf

/-! Away from the branch locus, convergence of periods on a fixed
compact segment follows from continuity of the horizontal lift and
the polynomial numerator. -/
noncomputable section
set_option maxHeartbeats 310000
namespace JSP1045.Prym.Neck
open Set Filter Topology Metric MeasureTheory
variable {X : Type} [TopologicalSpace X] {x : X} {a b : ℝ}

theorem segment {f : X → ℝ → ℂ}
    (h : ContinuousOn (Function.uncurry f) (Set.univ ×ˢ uIcc a b)) :
    Continuous (fun s => ∫ t in a..b, f s t) := by
  let c := fun t : ℝ => max (min a b) (min (max a b) t)
  have mem (t) : c t ∈ uIcc a b :=
    ⟨le_max_left _ _, max_le ((min_le_left a b).trans (le_max_left _ _)) (min_le_left _ _)⟩
  have ident (t) (ht : t ∈ uIcc a b) : c t = t :=
    (congrArg (max (min a b)) (min_eq_right ht.2)).trans (max_eq_right ht.1)
  let g := fun y : X => fun t => f y (c t)
  have cont : Continuous (Function.uncurry g) :=
    h.comp_continuous (f := fun z : X × ℝ => (z.1,c z.2))
      (by unfold c;fun_prop) (fun z => ⟨mem_univ _,mem z.2⟩)
  have eq : (fun y => ∫ t in a..b, g y t) = (fun y => ∫ t in a..b, f y t) := by
    funext y
    exact intervalIntegral.integral_congr fun t ht => congrArg (f y) (ident t ht)
  rw [← eq]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' cont a b

theorem horizontal {g y : X → ℝ → ℂ}
    (h : ContinuousOn (Function.uncurry g) (Set.univ ×ˢ uIcc a b))
    (c : ContinuousOn (Function.uncurry y) (Set.univ ×ˢ uIcc a b))
    (nz : ∀ s t, t ∈ uIcc a b → y s t ≠ 0) :
    Tendsto (fun s => ∫ t in a..b, g s t / y s t) (𝓝 x) (𝓝 (∫ t in a..b, g x t / y x t)) :=
  (segment (f := fun s t => g s t / y s t)
    (h.div c (fun z hz => nz z.1 z.2 hz.2))).continuousAt

end JSP1045.Prym.Neck
#print axioms JSP1045.Prym.Neck.horizontal
