import OAI.NumberTheory.Transcendence.Shared.Rank

/-! Split a quotient on the open defined by one minor. The identity
of the two complementary operators survives all specializations. -/
noncomputable section
namespace JSP1045.Prym.Pivot
open Matrix Function
variable {R n m k : Type} [CommRing R] [DecidableEq n] [Fintype n]
    [DecidableEq m] [Fintype m] [DecidableEq k] [Fintype k]

theorem complement (f : k ↪ n) (h : Fintype.card k + Fintype.card m = Fintype.card n) :
    ∃ g : m ↪ n, (∀ i j, f i ≠ g j) ∧ ∀ a, a ∈ Set.range f ∨ a ∈ Set.range g := by
  classical
  have c : Fintype.card m = Fintype.card ↥((Set.range f)ᶜ) := by
    rw [Fintype.card_compl_set,Fintype.card_range];omega
  let e := Fintype.equivOfCardEq c
  let g : m ↪ n := ⟨fun i => (e i).val,fun _ _ eq => e.injective (Subtype.ext eq)⟩
  refine ⟨g,fun i j a => (e j).prop ⟨i,a⟩,fun a => or_iff_not_imp_left.mpr fun ha => ?_⟩
  obtain ⟨j,t⟩ := e.surjective ⟨a,ha⟩
  exact ⟨j,congrArg Subtype.val t⟩

def inc (g : m ↪ n) : Matrix n m R := (1 : Matrix n n R).submatrix (Equiv.refl n) g
def proj (g : m ↪ n) : Matrix m n R := (1 : Matrix n n R).submatrix g (Equiv.refl n)

lemma prod (f : k ↪ n) (g : m ↪ n) :
    proj f * inc g = (1 : Matrix n n R).submatrix f g :=
  one_submatrix_mul _ (Equiv.refl n) _

theorem split (D : Matrix n n R) (f l : k ↪ n) (hu : IsUnit (D.submatrix f l))
    (h : Fintype.card k + Fintype.card m = Fintype.card n) :
    ∃ (P : Matrix m n R) (Q : Matrix n m R) (U : Matrix n n R),
      P * Q = 1 ∧ Q * P = 1 - D * U := by
  obtain ⟨g,disj,cover⟩ := complement f h
  have a : proj (R := R) f * (inc (R := R) g : Matrix n m R) = 0 := by
    rw [prod]
    ext i j
    simp [Matrix.one_apply,disj i j]
  have b : proj (R := R) g * (inc (R := R) g : Matrix n m R) = 1 := by rw [prod,submatrix_one_embedding]
  have c : proj (R := R) f * (D * inc (R := R) l) = D.submatrix f l := by
    unfold inc proj
    rw [mul_submatrix_one,one_submatrix_mul]
    rfl
  let U := inc (R := R) l * hu.unit⁻¹.val * proj (R := R) f
  let X := 1 - D * U
  have p : proj (R := R) f * X = 0 := by
    unfold X U
    rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,← Matrix.mul_assoc,
      ← Matrix.mul_assoc,Matrix.mul_assoc (proj (R := R) f) D,c,
      show D.submatrix f l * hu.unit⁻¹.val = 1 from Units.mul_inv hu.unit,Matrix.one_mul,sub_self]
  have q : X * inc (R := R) g = inc (R := R) g := by
    unfold X U
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,Matrix.mul_assoc,a,Matrix.mul_zero,
      Matrix.mul_zero,sub_zero]
  refine ⟨proj (R := R) g * X,inc (R := R) g,U,by rw [Matrix.mul_assoc,q,b],?_⟩
  change inc (R := R) g * (proj (R := R) g * X) = X
  have w : proj (R := R) f * (inc (R := R) g * (proj (R := R) g * X)) = proj (R := R) f * X := by
    rw [← Matrix.mul_assoc,a,Matrix.zero_mul,p]
  have v : proj (R := R) g * (inc (R := R) g * (proj (R := R) g * X)) = proj (R := R) g * X := by
    rw [← Matrix.mul_assoc,b,Matrix.one_mul]
  have get {t : Type} [DecidableEq t] [Fintype t] (r : t ↪ n) {C D : Matrix n n R}
      (e : proj (R := R) r * C = proj (R := R) r * D) (a : t) (b : n) :
      C (r a) b = D (r a) b := by
    unfold proj at e
    rw [one_submatrix_mul,one_submatrix_mul] at e
    exact congrArg (fun M : Matrix t n R => M a b) e
  ext i j
  rcases cover i with ⟨k,rfl⟩ | ⟨k,rfl⟩
  · exact get f w k j
  exact get g v k j

end JSP1045.Prym.Pivot
#print axioms JSP1045.Prym.Pivot.split
