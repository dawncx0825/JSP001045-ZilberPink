import JSP1045.PinkThetaClear
import JSP1045.PinkThetaPivot

/-! Symplectic elimination over the integers, using only the transformations
whose metaplectic norm is already known. -/
noncomputable section
namespace JSP1045.Jacobi.Sp
open Matrix OAI.NumberTheory.Transcendence.Exponential.Siegel
variable {g : ℕ} {S : Set (Fin g)} {i : Fin g} {v w : Vec g}

lemma send_b (hi : i ∉ S) (hv : Avoid S v) (h : ω v w = 1) :
    ∃ P ∈ moves S, act P v = b i := by
  obtain ⟨P,p,j,hj,t⟩ := pivot hv h
  obtain ⟨Q,q,-,-,f,-⟩ := shear_step hj hi (-1-y (act P v) i)
  let F := Gamma.flip i
  have m := flip_mem hi
  let R := F*(F*(F*(Q*P)))
  have r : R ∈ moves S := mul_mem m (mul_mem m (mul_mem m (mul_mem q p)))
  have u : x (act R v) i = 1 := by
    simp [R,F,flip_x,flip_y,f,t]
  obtain ⟨A,k,-,a⟩ := clear hi (hv.move r) u
  refine ⟨_,mul_mem m (mul_mem m (mul_mem m (mul_mem k r))),?_⟩
  simp only [act_mul,a]
  apply vec_ext <;> intro j <;> by_cases e : j = i <;> simp [flip_x,flip_y,e]

def Fixed (P : Gamma g) (S : Set (Fin g)) :=
  ∀ i ∈ S, act P (a i) = a i ∧ act P (b i) = b i

lemma step {P : Gamma g} (h : Fixed P S) (hi : i ∉ S) :
    ∃ Q ∈ moves S, Fixed (Q * P) (insert i S) := by
  have avo {v : Vec g} (hv : Avoid S v) : Avoid S (act P v) := by
    intro j hj
    have e := omega_act P v (a j)
    have f := omega_act P v (b j)
    rw [(h j hj).1,omega_a,omega_a] at e
    rw [(h j hj).2,omega_b,omega_b,neg_inj] at f
    rw [f,e]; exact hv j hj
  have a' : Avoid S (act P (a i)) :=
    avo (fun j hj => by simp [show j ≠ i from fun e => hi (e ▸ hj)])
  have b' : Avoid S (act P (b i)) :=
    avo (fun j hj => by simp [show j ≠ i from fun e => hi (e ▸ hj)])
  obtain ⟨R,r,t⟩ := send_b (w := act P (a i)) hi b' (by rw [omega_act,omega_a]; simp)
  have e := omega_act R (act P (a i)) (act P (b i))
  rw [t,omega_b,omega_act,omega_b,neg_inj,ax,ite_eq_left_iff.mpr (by simp)] at e
  obtain ⟨A,k,s,l⟩ := clear hi (a'.move r) e
  refine ⟨_,mul_mem k r,fun j hj => ?_⟩
  rcases Set.mem_insert_iff.mp hj with rfl|hj
  · simp only [act_mul,t,l,s,and_self]
  · simp only [act_mul,(h j hj).1,(h j hj).2,(r.2.2 j hj).1,(r.2.2 j hj).2,
      (k.2.2 j hj).1,(k.2.2 j hj).2,and_self]

theorem valid (P : Gamma g) : ValidMove P := by
  have r (T : Finset (Fin g)) : ∃ Q ∈ moves ∅, Fixed (Q*P) T := by
    induction T using Finset.induction_on with
    | empty => exact ⟨1,one_mem _,by simp [Fixed]⟩
    | @insert i T hi ih =>
      obtain ⟨Q,q,t⟩ := ih
      obtain ⟨R,k,w⟩ := step t (i := i) hi
      exact ⟨R * Q,mul_mem (shrink (Set.empty_subset _) k) q,by rw [mul_assoc,Finset.coe_insert]; exact w⟩
  obtain ⟨Q,q,t⟩ := r Finset.univ
  have e : Q * P = 1 := by
    apply Subtype.ext
    apply Matrix.ext_of_mulVec_single
    rintro (i|i)
    · exact (t i (Finset.mem_univ _)).1.trans (act_one _).symm
    · exact (t i (Finset.mem_univ _)).2.trans (act_one _).symm
  rw [← inv_eq_of_mul_eq_one_right e]
  intro τ h; exact q.2.1 h

end JSP1045.Jacobi.Sp
#print axioms JSP1045.Jacobi.Sp.valid
