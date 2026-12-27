module
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.TensorMonodromy

/-! A Picard–Lefschetz criterion for richness of a coupled family.
The two sets of transvections can be witnessed by separate loops of the
same arithmetic system. No smooth projective realization is assumed here. -/
@[expose] public section
noncomputable section
namespace JSP1045.Prym

open Matrix
open scoped Kronecker
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

/-- Vanishing classes, with the intersection functional and the
Picard–Lefschetz multiplicity absorbed into the function `c`. -/
structure Cycles (n : Type) [DecidableEq n] [Fintype n] where
  ι : Type
  δ : ι → n → ℂ
  c : ι → (n → ℂ) → ℂ
  T : ι → Matrix n n ℂ
  picard (i v) : T i *ᵥ v - v = c i v • δ i
  span : Submodule.span ℂ (Set.range δ) = ⊤
  detects (v) : v ≠ 0 → ∃ i, c i v ≠ 0
  connected (i j) : Relation.ReflTransGen (fun k l => c l (δ k) ≠ 0) i j

theorem Cycles.irreducible (D : Cycles n) (M : Submodule ℂ (n → ℂ))
    (stable : ∀ i, ∀ v ∈ M, D.T i *ᵥ v ∈ M) : M = ⊥ ∨ M = ⊤ := by
  refine or_iff_not_imp_left.mpr fun hm => ?_
  obtain ⟨v,hv,nv⟩ := (Submodule.ne_bot_iff _).mp hm
  obtain ⟨i,ni⟩ := D.detects v nv
  have step (k) {w} (hw : w ∈ M) (h : D.c k w ≠ 0) : D.δ k ∈ M := by
    have s := M.sub_mem (stable k _ hw) hw
    rw [D.picard] at s
    simpa [smul_smul,h] using M.smul_mem (D.c k w)⁻¹ s
  apply top_unique
  rw [← D.span,Submodule.span_le]
  rintro _ ⟨j,rfl⟩
  induction D.connected i j with
  | refl => exact step i hv ni
  | tail _ h ih => exact step _ ih h

theorem Cycles.span_top (D : Cycles n) {S : Set (Matrix n n ℂ)}
    (one : 1 ∈ S) (mul : ∀ A ∈ S, ∀ B ∈ S, A * B ∈ S)
    (mem : ∀ i, D.T i ∈ S) : Submodule.span ℂ S = ⊤ := by
  have h := span_irreducible (fun a : S => a.val) ⟨⟨_,one⟩,rfl⟩
    (fun a b => ⟨⟨_,mul _ a.property _ b.property⟩,rfl⟩)
    (fun M hm => D.irreducible M (fun i => hm ⟨_,mem i⟩))
  simpa only [Subtype.range_coe] using h

variable {S : Hall}
local notation "η" => algebraMap ℚ ℂ

/-- Complex Betti matrices realized by loops of the given marked base. -/
def matrices (V : ArithmeticSystem 2 S n) (x : S.Mark) : Set (Matrix n n ℂ) :=
  Set.range fun p => (V.betti x x p).val.map η

lemma id_mem (V : ArithmeticSystem 2 S n) (x : S.Mark) : 1 ∈ matrices V x :=
  ⟨.refl _, by simp⟩

lemma mul_mem {V : ArithmeticSystem 2 S n} {x : S.Mark} {A B}
    (a : A ∈ matrices V x) (b : B ∈ matrices V x) : A * B ∈ matrices V x := by
  obtain ⟨p,rfl⟩ := a
  obtain ⟨q,rfl⟩ := b
  exact ⟨q.trans p, by dsimp only; rw [V.betti_trans _ x, Units.val_mul, Matrix.map_mul]⟩

theorem rich (V : ArithmeticSystem 2 S n) (x : S.Mark) (D : Cycles n)
    (mem : ∀ i, D.T i ∈ matrices V x) : Rich V :=
  (rich_betti_iff V x).mpr (D.span_top (id_mem V x) (fun _ a _ b => mul_mem a b) mem)

/-- Independent Picard–Lefschetz loops in two directions give full
monodromy for the product. This also applies to a Tate twist since
geometric loops act trivially on the Tate factor. -/
theorem coupled_rich (V : ArithmeticSystem 2 S (n × m)) (x : S.Mark)
    (D : Cycles n) (E : Cycles m)
    (left : ∀ i, D.T i ⊗ₖ (1 : Matrix m m ℂ) ∈ matrices V x)
    (right : ∀ j, (1 : Matrix n n ℂ) ⊗ₖ E.T j ∈ matrices V x) : Rich V := by
  let L := {A : Matrix n n ℂ | A ⊗ₖ (1 : Matrix m m ℂ) ∈ matrices V x}
  let R := {B : Matrix m m ℂ | (1 : Matrix n n ℂ) ⊗ₖ B ∈ matrices V x}
  have l : Submodule.span ℂ L = ⊤ := by
    apply D.span_top _ _ left
    · change (1 : Matrix n n ℂ) ⊗ₖ (1 : Matrix m m ℂ) ∈ matrices V x
      rw [one_kronecker_one]
      exact id_mem V x
    · intro A a B b
      simp only [L,Set.mem_ofPred_eq] at a b ⊢
      simpa only [← mul_kronecker_mul,one_mul] using mul_mem a b
  have r : Submodule.span ℂ R = ⊤ := by
    apply E.span_top _ _ right
    · change (1 : Matrix n n ℂ) ⊗ₖ (1 : Matrix m m ℂ) ∈ matrices V x
      rw [one_kronecker_one]
      exact id_mem V x
    · intro A a B b
      simp only [R,Set.mem_ofPred_eq] at a b ⊢
      simpa only [← mul_kronecker_mul,one_mul] using mul_mem a b
  rw [rich_betti_iff V x]
  rw [← Subtype.range_coe (s := L)] at l
  rw [← Subtype.range_coe (s := R)] at r
  apply kron_full l r
  rintro ⟨A,a⟩ ⟨B,b⟩
  apply Submodule.subset_span
  change A ⊗ₖ B ∈ matrices V x
  simp only [L,R,Set.mem_ofPred_eq] at a b
  simpa only [← mul_kronecker_mul,one_mul,mul_one] using mul_mem a b

end JSP1045.Prym
#print axioms JSP1045.Prym.coupled_rich
