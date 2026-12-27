import JSP1045.PrymVanAction

/-! Splitting off a nonzero pencil direction. Translation by t in the
last factor is translation by t v before this homeomorphism. -/
noncomputable section
namespace JSP1045.Prym.DoubleCover
open Set Function Filter Topology

variable {ι : Type} (i : ι) (u v : ι → ℂ)

abbrev Side := (j : {j : ι // j ≠ i}) → ℂ

def split (h : v i ≠ 0) : (ι → ℂ) ≃ₜ Side i × ℂ := by
  classical
  let t : (ι → ℂ) → ℂ := fun x => (x i - u i) / v i
  let f : (ι → ℂ) → Side i × ℂ :=
    fun x => (fun j => x j.val - u j.val - t x * v j.val, t x)
  let g : Side i × ℂ → (ι → ℂ) :=
    fun p j => u j + p.2 * v j + if h : j = i then 0 else p.1 ⟨j,h⟩
  have e (p) : t (g p) = p.2 := by
    simp [t,g,mul_div_cancel_right₀ _ h]
  refine ⟨⟨f,g,?_,?_⟩,?_,?_⟩
  · intro x
    funext j
    by_cases k : j = i
    · subst j
      simp [f,g,t,div_mul_cancel₀ _ h]
    · simp only [f,g,dite_eq_right k];ring
  · intro p
    refine Prod.ext ?_ (e p)
    funext j
    dsimp only [f]
    rw [e]
    simp only [g,dite_eq_right j.prop]
    ring
  · unfold f t;fun_prop
  · refine continuous_pi fun j => ?_
    by_cases k : j = i
    · simp only [g,dite_eq_left k];fun_prop
    · simp only [g,dite_eq_right k];fun_prop

lemma split_line (h : v i ≠ 0) (z : ℂ) :
    (split i u v h).symm (0,z) = u + z • v := by
  classical
  funext j
  by_cases k : j = i <;> simp [split,k]

lemma split_translate (h : v i ≠ 0) (x : Side i × ℂ) (z : ℂ) :
    (split i u v h).symm (x.1,x.2+z) = (split i u v h).symm x + z • v := by
  classical
  funext j
  by_cases k : j = i <;> simp [split,k] <;> ring

end JSP1045.Prym.DoubleCover
#print axioms JSP1045.Prym.DoubleCover.split_line
#print axioms JSP1045.Prym.DoubleCover.split_translate
