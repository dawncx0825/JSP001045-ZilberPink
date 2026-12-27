import JSP1045.PinkThetaShear
noncomputable section
namespace JSP1045.Jacobi.Sp
open Matrix OAI.NumberTheory.Transcendence.Exponential.Siegel
variable {g : ℕ} {S : Set (Fin g)} {i j : Fin g} {v : Vec g}

lemma clear_one (hi : i ∉ S) (hj : j ∉ S) (ne : j ≠ i) (pv : x v i = 1) :
    ∃ P ∈ moves S, act P (b i) = b i ∧ x (act P v) i = 1 ∧
      x (act P v) j = 0 ∧ y (act P v) j = 0 ∧
      ∀ k, k ≠ i → k ≠ j → x (act P v) k = x v k ∧ y (act P v) k = y v k := by
  obtain ⟨P,hP,e,bp,t,d⟩ := shear_step hi hj (-y v j)
  obtain ⟨Q,hQ,f,bq,u,c⟩ := shear_step hi hj (x v j)
  have r : act (Gamma.flip j) (b i) = b i := by
    apply vec_ext <;> intro k <;> by_cases h : k = j <;> simp [flip_x,flip_y,h,ne]
  refine ⟨_,mul_mem hQ (mul_mem (flip_mem hj) hP),?_,?_,?_,?_,?_⟩
  · rw [act_mul,act_mul,bp,r,bq]
  · simp [f,flip_x,ne.symm,e,pv]
  · simp [f,flip_x,t,pv]
  · simp [u,flip_x,flip_y,ne.symm,e,pv]
  intro k ki kj
  simp [f,c _ _ ki kj,flip_x,flip_y,kj,d _ _ ki kj,e]

lemma clear_set (hi : i ∉ S) (T : Finset (Fin g)) (v : Vec g) (pv : x v i = 1) :
    ∃ P ∈ moves S, act P (b i) = b i ∧ x (act P v) i = 1 ∧
      ∀ j ∈ T, j ∉ S → j ≠ i → x (act P v) j = 0 ∧ y (act P v) j = 0 := by
  induction T using Finset.induction_on with
  | empty => exact ⟨1,one_mem _,act_one _,by rw [act_one,pv],by simp⟩
  | @insert j T hj ih =>
    obtain ⟨P,p,r,w,t⟩ := ih
    by_cases e : j ∉ S ∧ j ≠ i
    · obtain ⟨Q,q,s,b,u,z,k⟩ := clear_one hi e.1 e.2 w
      refine ⟨Q*P,mul_mem q p,by rw [act_mul,r,s],by rw [act_mul,b],?_⟩
      intro l hl n a
      rw [act_mul]
      rcases Finset.mem_insert.mp hl with rfl|m
      · exact ⟨u,z⟩
      have d := k l a (by rintro rfl; contradiction)
      rw [d.1,d.2]; exact t l m n a
    refine ⟨P,p,r,w,fun l hl n a => t l ?_ n a⟩
    rcases Finset.mem_insert.mp hl with rfl|m
    · exact (e ⟨n,a⟩).elim
    exact m

theorem clear (hi : i ∉ S) (hv : Avoid S v) (pv : x v i = 1) :
    ∃ P ∈ moves S, act P (b i) = b i ∧ act P v = a i := by
  obtain ⟨P,p,r,w,t⟩ := clear_set hi Finset.univ v pv
  obtain ⟨Q,q,u,s,b,k⟩ := shear_step hi hi (-y (act P v) i)
  refine ⟨Q*P,mul_mem q p,by rw [act_mul,r,s],?_⟩
  have h (j) (ne : j ≠ i) : x (act P v) j = 0 ∧ y (act P v) j = 0 := by
    by_cases a : j ∈ S
    · exact hv.move p j a
    exact t j (Finset.mem_univ _) a ne
  rw [act_mul]
  apply vec_ext <;> intro j <;> by_cases e : j = i
  · simp [u,e,w]
  · simp [u,e,(h j e).1]
  · simp [e,b,w]
  · simp [k _ _ e e,(h j e).2]

end JSP1045.Jacobi.Sp
#print axioms JSP1045.Jacobi.Sp.clear
