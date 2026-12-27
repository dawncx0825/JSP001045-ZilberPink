import OAI.AlgebraicGeometry.ZilberPink.Period.TensorFlag

/-! Triangular Frobenius matrices and all their tensor expressions.
The auxiliary label orders Jordan chains inside a weight block.
Semisimplicity is not required. -/
noncomputable section
namespace JSP1045.FrobWeight

open Matrix
open OAI.NumberTheory.Transcendence Groups
open OAI.AlgebraicGeometry.ZilberPink.Period

variable {n m : Type} 
    {w t : n → ℤ} {v u : m → ℤ} {A : Matrix n n ℂ} {B : Matrix m m ℂ} {q : ℝ}

def Upper (w t : n → ℤ) (A : Matrix n n ℂ) : Prop :=
  ∀ i j, A i j ≠ 0 → i = j ∨ w i < w j ∨ (w i = w j ∧ t i < t j)

def Weil (q : ℝ) (w : n → ℤ) (A : Matrix n n ℂ) : Prop :=
  ∀ i, ‖A i i‖ ^ 2 = q ^ w i

lemma Upper.sum (h : Upper w t A) (k : Upper v u B) :
    Upper (Sum.elim w v) (Sum.elim t u) (fromBlocks A 0 0 B) := by
  rintro (i|i) (j|j) <;> simp only [fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,
    fromBlocks_apply₂₂,Sum.inl.injEq,Sum.inr.injEq,Sum.elim_inl,Sum.elim_inr,Matrix.zero_apply,
    ne_eq,not_true_eq_false,false_implies]
  · exact h i j
  · exact k i j

open scoped Kronecker

lemma Upper.tens (h : Upper w t A) (k : Upper v u B) :
    Upper (fun i => w i.1 + v i.2) (fun i => t i.1 + u i.2) (A ⊗ₖ B) := by
  rintro ⟨i,j⟩ ⟨i',j'⟩ e
  change A i i' * B j j' ≠ 0 at e
  have a := h _ _ (left_ne_zero_of_mul e)
  have b := k _ _ (right_ne_zero_of_mul e)
  by_cases hh : i = i' ∧ j = j'
  · exact Or.inl (Prod.ext hh.1 hh.2)
  right
  simp only
  rcases a with rfl|a|a <;> rcases b with rfl|b|b <;> first | omega | contradiction | simp_all

lemma Upper.transp (h : Upper w t A) : Upper (-w) (-t) Aᵀ := by
  intro i j e
  rcases h j i e with rfl|a|a
  · exact Or.inl rfl
  · exact Or.inr (Or.inl (neg_lt_neg a))
  · exact Or.inr (Or.inr ⟨congrArg Neg.neg a.1.symm,neg_lt_neg a.2⟩)

lemma Weil.sum (h : Weil q w A) (k : Weil q v B) :
    Weil q (Sum.elim w v) (fromBlocks A 0 0 B) := by
  rintro (i|i)
  · exact h i
  · exact k i

lemma Weil.tens (hq : q ≠ 0) (h : Weil q w A) (k : Weil q v B) :
    Weil q (fun i => w i.1 + v i.2) (A ⊗ₖ B) := by
  rintro ⟨i,j⟩
  change ‖A i i * B j j‖ ^ 2 = q ^ (w i + v j)
  rw [norm_mul,mul_pow,h,k,zpow_add₀ hq]

variable [Fintype n]

private lemma maximal {P : n → Prop} (w t : n → ℤ) {i : n} (h : P i) :
    ∃ j, P j ∧ w i ≤ w j ∧ ∀ k, P k → ¬(w j < w k ∨ (w j = w k ∧ t j < t k)) := by
  classical
  let S := Finset.univ.filter P
  have e (k) : k ∈ S ↔ P k := by simp [S]
  obtain ⟨a,ha,ma⟩ := S.exists_max_image w ⟨i,(e _).mpr h⟩
  let T := S.filter (fun j => w j = w a)
  obtain ⟨b,hb,mb⟩ := T.exists_max_image t ⟨a,Finset.mem_filter.mpr ⟨ha,rfl⟩⟩
  obtain ⟨bs,bw⟩ := Finset.mem_filter.mp hb
  refine ⟨b,(e _).mp bs,bw.symm ▸ ma i ((e i).mpr h),fun k hk => ?_⟩
  have km := ma k ((e k).mpr hk)
  have kt : w k = w a → t k ≤ t b := fun h' => mb _ (Finset.mem_filter.mpr ⟨(e k).mpr hk,h'⟩)
  omega

lemma fixed_zero (hq : 1 < q) (h : Upper w t A) (k : Weil q w A)
    {x : n → ℂ} (fix : A *ᵥ x = x) (i : n) (pos : 0 < w i) : x i = 0 := by
  by_contra nz
  obtain ⟨j,hj,ij,mj⟩ := maximal (P := fun z => x z ≠ 0) w t nz
  have diag : A j j * x j = x j := by
    refine Eq.trans ?_ (congrFun fix j)
    change A j j * x j = ∑ z, A j z * x z
    symm
    apply Finset.sum_eq_single_of_mem j (Finset.mem_univ j)
    intro z _ ne
    by_contra h'
    exact mj z (right_ne_zero_of_mul h') ((h _ _ (left_ne_zero_of_mul h')).resolve_left (Ne.symm ne))
  have eq := mul_right_cancel₀ hj (diag.trans (one_mul (x j)).symm)
  have nq := one_lt_zpow₀ hq (pos.trans_le ij)
  rw [← k j,eq,norm_one,one_pow] at nq
  exact lt_irrefl _ nq

variable [DecidableEq n]

lemma Upper.inv {F : GL n ℂ} (h : Upper w t F.val)
    (d : ∀ i, F.val i i ≠ 0) : Upper w t (F⁻¹).val := by
  intro i j ne
  by_contra hbad
  let P (k : n) := (F⁻¹).val k j ≠ 0 ∧ ¬(k = j ∨ w k < w j ∨ (w k = w j ∧ t k < t j))
  obtain ⟨a,ha,_,maxa⟩ := maximal (P := P) w t (i := i) ⟨ne,hbad⟩
  have neq : a ≠ j := fun e => ha.2 (Or.inl e)
  have eq : (F.val * (F⁻¹).val) a j = F.val a a * (F⁻¹).val a j := by
    rw [mul_apply]
    apply Finset.sum_eq_single_of_mem a (Finset.mem_univ _)
    intro k _ ek
    by_contra nz
    have first := (h _ _ (left_ne_zero_of_mul nz)).resolve_left (Ne.symm ek)
    refine maxa k ⟨right_ne_zero_of_mul nz,?_⟩ first
    rintro (rfl|s|s)
    · exact ha.2 (Or.inr first)
    · exact ha.2 (Or.inr (by omega))
    · exact ha.2 (Or.inr (by omega))
  rw [← Units.val_mul,mul_inv_cancel,Units.val_one,one_apply_ne neq] at eq
  exact mul_ne_zero (d a) ha.1 eq.symm

lemma dual {F : GL n ℂ} (hq : q ≠ 0) (h : Upper w t F.val) (k : Weil q w F.val) :
    Upper (-w) (-t) (glDual F).val ∧ Weil q (-w) (glDual F).val := by
  have nd (i : n) : F.val i i ≠ 0 := by
    intro e
    have hh := k i
    rw [e,norm_zero,zero_pow (by decide : (2 : ℕ) ≠ 0)] at hh
    exact zpow_ne_zero _ hq hh.symm
  have h' := h.inv nd
  refine ⟨h'.transp,fun i => ?_⟩
  have eq : (F.val * (F⁻¹).val) i i = F.val i i * (F⁻¹).val i i := by
    rw [mul_apply]
    apply Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
    intro j _ ne
    by_contra nz
    have l := (h _ _ (left_ne_zero_of_mul nz)).resolve_left (Ne.symm ne)
    have r := (h' _ _ (right_ne_zero_of_mul nz)).resolve_left ne
    omega
  rw [← Units.val_mul,mul_inv_cancel,Units.val_one,one_apply_eq] at eq
  change ‖(F⁻¹).val i i‖ ^ 2 = q ^ (-w i)
  rw [_root_.zpow_neg,← k,← _root_.inv_pow,← norm_inv,show (F.val i i)⁻¹ = (F⁻¹).val i i from mul_left_cancel₀ (nd i) ((mul_inv_cancel₀ (nd i)).trans eq)]

lemma expression {F : GL n ℂ} (hq : q ≠ 0) (h : Upper w t F.val) (k : Weil q w F.val)
    (e : TensorExpr) : Upper (wt e w) (wt e t) (e.eval F).val ∧
      Weil q (wt e w) (e.eval F).val := by
  induction e with
  | x => exact ⟨h,k⟩
  | one =>
    refine ⟨fun i j _ => Or.inl (Subsingleton.elim ..), fun i => ?_⟩
    change ‖(1 : Matrix Unit Unit ℂ) i i‖ ^ 2 = q ^ (0 : ℤ)
    simp
  | plus e f x y => exact ⟨x.1.sum y.1,x.2.sum y.2⟩
  | tens e f x y => exact ⟨x.1.tens y.1,x.2.tens hq y.2⟩
  | dual e x => exact dual hq x.1 x.2

end JSP1045.FrobWeight
#print axioms JSP1045.FrobWeight.fixed_zero
