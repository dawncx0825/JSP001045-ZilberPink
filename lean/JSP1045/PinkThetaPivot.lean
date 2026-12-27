import JSP1045.PinkThetaShear
noncomputable section
namespace JSP1045.Jacobi.Sp
open Matrix OAI.NumberTheory.Transcendence.Exponential.Siegel
variable {g : ℕ} {S : Set (Fin g)} {i j : Fin g} {v : Vec g}

def MinAt (S : Set (Fin g)) (v : Vec g) (i : Fin g) : Prop :=
  x v i ≠ 0 ∧ ∀ P ∈ moves S, ∀ j, j ∉ S → x (act P v) j ≠ 0 →
    (x v i).natAbs ≤ (x (act P v) j).natAbs

lemma MinAt.div_y (h : MinAt S v i) (hi : i ∉ S) (hj : j ∉ S) : x v i ∣ y v j := by
  rw [Int.dvd_iff_emod_eq_zero]
  obtain ⟨P,p,-,-,e,-⟩ := shear_step hi hj (-(y v j / x v i))
  have eq : x (act (Gamma.flip j * P) v) j = y v j % x v i := by
    rw [act_mul,flip_x,if_pos rfl,e,Int.emod_def]; ring
  by_contra ne
  have r := h.2 _ (mul_mem (flip_mem hj) p) j hj (by rwa [eq])
  rw [eq] at r
  have lt := Int.emod_lt_abs (y v j) h.1
  have ge := Int.emod_nonneg (y v j) h.1
  have u : |x v i| ≤ |y v j % x v i| := by simpa [Int.natCast_natAbs] using (Int.ofNat_le.mpr r)
  rw [abs_of_nonneg ge] at u
  exact lt.not_ge u

lemma MinAt.div_x (h : MinAt S v i) (hi : i ∉ S) (hj : j ∉ S) : x v i ∣ x v j := by
  by_cases eq : i = j
  · rw [eq]
  have m : MinAt S (act (Gamma.flip j) v) i := by
    refine ⟨by simpa [flip_x,eq] using h.1,fun P hp k hk hn => ?_⟩
    rw [flip_x,if_neg eq]
    simpa only [act_mul] using h.2 _ (mul_mem hp (flip_mem hj)) k hk (by rwa [act_mul])
  simpa [flip_x,flip_y,eq] using m.div_y hi hj

theorem pivot {w : Vec g} (hv : Avoid S v) (p : ω v w = 1) :
    ∃ P ∈ moves S, ∃ i, i ∉ S ∧ x (act P v) i = 1 := by
  let C : Set ℕ := {n | n ≠ 0 ∧ ∃ P ∈ moves S, ∃ j, j ∉ S ∧ (x (act P v) j).natAbs = n}
  have z : C.Nonempty := by
    by_contra h
    have u : v = 0 := by
      apply vec_ext <;> intro j
      · by_cases hj : j ∈ S
        · exact (hv j hj).1
        change _ = 0
        by_contra n
        exact h ⟨_,Int.natAbs_ne_zero.mpr n,1,one_mem _,j,hj,by rw [act_one]⟩
      · by_cases hj : j ∈ S
        · exact (hv j hj).2
        change _ = 0
        by_contra n
        exact h ⟨_,Int.natAbs_ne_zero.mpr n,_,flip_mem hj,j,hj,by rw [flip_x,if_pos rfl]⟩
    simp [ω,u] at p
  obtain ⟨n,⟨nz,P,hP,j,hj,e⟩,least⟩ := wellFounded_lt.has_min C z
  have m : MinAt S (act P v) j := by
    refine ⟨Int.natAbs_ne_zero.mp (e.symm ▸ nz),fun Q hQ k hk ne => ?_⟩
    rw [e]
    exact le_of_not_gt (least _ ⟨Int.natAbs_ne_zero.mpr ne,Q * P,mul_mem hQ hP,k,hk,by rw [act_mul]⟩)
  have d : x (act P v) j ∣ 1 := by
    rw [← p,← omega_act P,ω,pair_blocks]
    apply dvd_sub <;> apply Finset.dvd_sum <;> intro k _ <;> apply dvd_mul_of_dvd_left
    · by_cases hk : k ∈ S
      · change _ ∣ y (act P v) k; exact ((hv.move hP k hk).2).symm ▸ dvd_zero _
      exact m.div_y hj hk
    · by_cases hk : k ∈ S
      · change _ ∣ x (act P v) k; exact ((hv.move hP k hk).1).symm ▸ dvd_zero _
      exact m.div_x hj hk
  rcases Int.isUnit_iff.mp (isUnit_of_dvd_one d) with l|l
  · exact ⟨P,hP,j,hj,l⟩
  · exact ⟨_,mul_mem (flip_mem hj) (mul_mem (flip_mem hj) hP),j,hj,
      by simp [flip_x,flip_y,l]⟩

end JSP1045.Jacobi.Sp
#print axioms JSP1045.Jacobi.Sp.pivot
