import JSP1045.PinkThetaMoves
noncomputable section
namespace JSP1045.Jacobi.Sp
open Matrix OAI.NumberTheory.Transcendence.Exponential.Siegel
variable {g : ℕ} {S : Set (Fin g)} {i j : Fin g} {P : Gamma g}

theorem shear_step (hi : i ∉ S) (hj : j ∉ S) (n : ℤ) :
    ∃ P ∈ moves S, (∀ v, x (act P v) = x v) ∧ (∀ k, act P (b k) = b k) ∧
      (∀ v, y (act P v) j = n * x v i + y v j) ∧
      ∀ v l, l ≠ i → l ≠ j → y (act P v) l = y v l := by
  by_cases h : j = i
  · subst j
    have t : (single i i n).IsSymm := by rw [IsSymm,transpose_single]
    refine ⟨_,shift_mem t (fun l hl r => by
      simp [single_apply,show i ≠ l from fun e => hi (e.symm ▸ hl)]),shift_x t,?_,?_,?_⟩
    · intro k
      have e : x (b k) = 0 := by ext; simp
      apply vec_ext <;> intro l <;> simp [shift_x,shift_y,e]
    · intro v; simp [shift_y,single_mulVec]
    · intro v l a _; simp [shift_y,single_mulVec,Pi.single_apply,a,a.symm]
  have t : (single j i n + single i j n).IsSymm := by
    rw [IsSymm,transpose_add,transpose_single,transpose_single,add_comm]
  refine ⟨_,shift_mem t (fun l hl r => by
    simp [single_apply,show i ≠ l from fun e => hi (e.symm ▸ hl),
      show j ≠ l from fun e => hj (e.symm ▸ hl)]),shift_x t,?_,?_,?_⟩
  · intro k
    have e : x (b k) = 0 := by ext; simp
    apply vec_ext <;> intro l <;> simp [shift_x,shift_y,e]
  · intro v; simp [shift_y,add_mulVec,single_mulVec,Pi.single_apply,h,Ne.symm h]
  · intro v l a b; simp [shift_y,add_mulVec,single_mulVec,Pi.single_apply,a,a.symm,b,b.symm]

def Avoid (S : Set (Fin g)) (v : Vec g) := ∀ i ∈ S, x v i = 0 ∧ y v i = 0

lemma Avoid.move {v : Vec g} (h : Avoid S v) (p : P ∈ moves S) : Avoid S (act P v) := by
  intro i hi
  have t := p.2.2 i hi
  have f := omega_act P v (a i)
  have k := omega_act P v (b i)
  rw [t.1,omega_a,omega_a] at f
  rw [t.2,omega_b,omega_b,neg_inj] at k
  rw [f,k]
  exact h i hi
end JSP1045.Jacobi.Sp
