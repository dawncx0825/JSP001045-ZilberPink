import JSP1045.PrymLoopVaryParts

/-! Split paths in a fibre by following the two halves of their
projection. The projection need not be globally injective. -/
noncomputable section
set_option maxHeartbeats 240000
namespace JSP1045.Prym.Near.Vary
open scoped unitInterval

theorem split_path {X Y : Type} [TopologicalSpace Y] {x y : Y} {f g : Strip X}
    {a : ℝ × I} {j : Y → X} (p : Path x y) (e : f a 1 = g a 0)
    (h : ∀ i, j (p i) = splice f g a i) :
    ∃ (z : Y) (l : Path x z) (r : Path z y), p = l.trans r ∧
      (∀ i, j (l i) = f a i) ∧ ∀ i, j (r i) = g a i := by
  let u (i : I) : I := ⟨i.val / 2,by constructor <;> linarith [i.prop.1,i.prop.2]⟩
  let v (i : I) : I := ⟨(i.val+1) / 2,by constructor <;> linarith [i.prop.1,i.prop.2]⟩
  have e₀ : u 0 = 0 := Subtype.ext (by simp [u])
  have e₁ : v 1 = 1 := Subtype.ext (by norm_num [v])
  have em : v 0 = u 1 := Subtype.ext (by simp [u,v])
  let l : Path x (p (u 1)) := ⟨⟨fun i => p (u i), by unfold u; fun_prop⟩,
    by simp [e₀],rfl⟩
  let r : Path (p (u 1)) y := ⟨⟨fun i => p (v i), by unfold v; fun_prop⟩,
    by simp [em],by simp [e₁]⟩
  have first (i : I) : j (l i) = f a i := by
    change j (p (u i)) = _
    rw [h,splice,dite_eq_left (show (u i).val ≤ 1 / 2 by dsimp [u];linarith [i.prop.2])]
    exact congrArg (f a) (Subtype.ext (show 2 * (i.val / 2) = i.val by ring))
  refine ⟨_,l,r,?_,first,?_⟩
  · ext i
    rw [Path.trans_apply]
    split
    · apply congrArg p
      exact Subtype.ext (show i.val = 2*i.val / 2 by ring)
    · apply congrArg p
      exact Subtype.ext (show i.val = (2*i.val-1+1) / 2 by ring)
  · intro i
    by_cases z : i = 0
    · subst i
      rw [r.source,← e,← first,l.target]
    have pos : 0 < i.val := lt_of_le_of_ne i.prop.1 (fun d => z (Subtype.ext d.symm))
    change j (p (v i)) = _
    rw [h,splice,dite_eq_right (show ¬(v i).val ≤ 1 / 2 by dsimp [v];linarith)]
    exact congrArg (g a) (Subtype.ext (show 2 * ((i.val+1) / 2) - 1 = i.val by ring))

end JSP1045.Prym.Near.Vary
#print axioms JSP1045.Prym.Near.Vary.split_path
