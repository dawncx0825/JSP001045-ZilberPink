import JSP1045.MarkFrobFlag

/-! The three weights for the relative cohomology of a pair lead to
a triangular Frobenius test on the panel and its tensor constructions. -/
noncomputable section
namespace JSP1045.FrobWeight

open Matrix Polynomial
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags

variable {n : Type} [Fintype n] [DecidableEq n] {M : MHS n} {F : GL n ℂ} {q : ℝ}

private def cut (L : ℕ) (k : ℤ) : ℤ :=
  if k < 0 then -1 else if k = 0 then 0 else if k = 1 then L else (L:ℤ)+1

private lemma cut_lt {L : ℕ} {k i : ℤ} (hi : 0 ≤ i) (hi' : i ≤ (L:ℤ)+1) :
    cut L k < i ↔ k < wtAt L i := by
  unfold cut wtAt
  split_ifs <;> omega

private lemma cut_flag (h : Relative q M F) {l : List ℂ}
    (kill : ∀ v ∈ M.W 1, aeval F.val (product l) *ᵥ v ∈ M.W 0) (k : ℤ) :
    M.W k = flag M F l (cut l.length k) := by
  unfold cut
  split
  · rw [show flag M F l (-1) = ⊥ by simp [flag]]
    exact le_antisymm ((M.opposed.monoW (show k ≤ -1 by omega)).trans h.bot.le) bot_le
  split
  · subst k; exact flag_zero.symm
  split
  · subst k; exact (flag_full kill).symm
  rw [show flag M F l ((l.length:ℤ)+1) = ⊤ by rw [flag,ite_eq_right (by omega),ite_eq_left (by omega)]]
  exact le_antisymm le_top (h.top.ge.trans (M.opposed.monoW (by omega)))

theorem Relative.frobenius (h : Relative q M F) : Frobenius q M F := by
  obtain ⟨l,hl,kill⟩ := h.roots
  have top : flag M F l ((l.length:ℤ)+1) = ⊤ := by
    rw [flag,ite_eq_right (by omega),ite_eq_left (by omega)]
  have good : ModuleFlag.Good (fun i => flag M F l (-i)) := by
    refine ⟨fun _ _ hij => flag_mono h l (neg_le_neg hij),
      ⟨-((l.length:ℤ)+1),?_⟩,⟨1,by simp [flag]⟩⟩
    simpa only [neg_neg] using top
  obtain ⟨C,d,hC⟩ := good.exists_framed
  let t : n → ℤ := fun i => - d i
  let w : n → ℤ := fun i => wtAt l.length (t i)
  have mem (k : ℤ) (x : n → ℂ) :
      x ∈ flag M F l k ↔ ∀ i, k < t i → ((C⁻¹).val *ᵥ x) i = 0 := by
    have eq := congrFun hC (-k)
    change flag M F l (- - k) = _ at eq
    rw [neg_neg] at eq
    rw [eq,mem_framed_iff]
    refine forall_congr' fun i => ?_
    exact imp_congr (by unfold t; omega) Iff.rfl
  let col (i : n) := C.val *ᵥ Pi.single i (1:ℂ)
  have inv_col (i) : (C⁻¹).val *ᵥ col i = Pi.single i (1:ℂ) := by
    unfold col
    rw [mulVec_mulVec,Units.inv_mul,one_mulVec]
  have incl (i) (k : ℤ) : col i ∈ flag M F l k ↔ t i ≤ k := by
    rw [mem,inv_col]
    constructor
    · intro H
      by_contra! e
      simpa using H i e
    · intro H j hj
      exact Pi.single_eq_of_ne (show j ≠ i by rintro rfl; omega) _
  have lo (i) : 0 ≤ t i := by
    by_contra! e
    have hi := (incl i (t i)).mpr le_rfl
    rw [flag,ite_eq_left e,Submodule.mem_bot] at hi
    have E := congrFun (inv_col i) i
    simp [hi] at E
  have hi (i) : t i ≤ (l.length:ℤ)+1 := (incl i _).mp (by rw [top]; trivial)
  refine ⟨C,w,t,?_,?_⟩
  · funext j
    ext x
    rw [cut_flag h kill,mem,mem_framed_iff]
    refine forall_congr' fun i => imp_congr ?_ Iff.rfl
    rw [cut_lt (lo i) (hi i),Pi.neg_apply]
    unfold w
    omega
  have action (j : n) : ∃ z : ℂ, ‖z‖ ^ 2 = q ^ w j ∧
      ∀ i, t j ≤ t i → (C⁻¹ * F * C).val i j = z * (Pi.single j 1 : n → ℂ) i := by
    obtain ⟨z,hz,hs⟩ := flag_step h hl kill (t j) (lo j) (hi j)
    refine ⟨z,hz,fun i hi => ?_⟩
    have hh := (mem _ _).mp (hs (col j) ((incl j _).mpr le_rfl)) i
      (show t j - 1 < t i by omega)
    rw [mulVec_sub,mulVec_smul,inv_col,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_eq_zero] at hh
    simp only [col,mulVec_mulVec,← mul_assoc] at hh
    rw [mulVec_single,show MulOpposite.op (1:ℂ) = 1 from rfl,one_smul] at hh
    exact hh
  constructor
  · intro i j hij
    by_cases hne : i = j
    · exact Or.inl hne
    have hlt : t i < t j := by
      by_contra! bad
      obtain ⟨z,_,hz⟩ := action j
      exact hij (by rw [hz _ bad,Pi.single_eq_of_ne hne,mul_zero])
    have hw : w i ≤ w j := by unfold w wtAt; split_ifs <;> omega
    exact Or.inr (hw.lt_or_eq.imp_right fun e => ⟨e,hlt⟩)
  · intro j
    obtain ⟨z,hz,hj⟩ := action j
    rw [hj j le_rfl,Pi.single_eq_same,mul_one,hz]

end JSP1045.FrobWeight
#print axioms JSP1045.FrobWeight.Relative.frobenius
