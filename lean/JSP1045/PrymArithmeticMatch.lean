import JSP1045.PrymSignDrop

/-! From analytic monodromy and a quadratic test on a graph vector
to equality on all arithmetic paths after finite étale restriction. -/
noncomputable section
namespace JSP1045.Prym
open Matrix OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems

theorem Scalars.transport {F G J U V : Type} [Field F] [AddCommGroup U] [Module F U]
    [AddCommGroup V] [Module F V] {A : G → U ≃ₗ[F] U} {B : J → V ≃ₗ[F] V}
    (h : Scalars F A) (f : G → J) (e : U ≃ₗ[F] V)
    (eq : ∀ g v, e (A g v) = B (f g) (e v)) : Scalars F B := by
  intro T comm
  let S := e.symm.toLinearMap.comp (T.comp e.toLinearMap)
  have c (g v) : S (A g v) = A g (S v) := by
    apply e.injective
    rw [eq]
    change e (e.symm (T (e (A g v)))) = B (f g) (e (e.symm (T (e v))))
    rw [e.apply_symm_apply,e.apply_symm_apply,eq,comm]
  obtain ⟨a,p⟩ := h S c
  refine ⟨a, fun y => ?_⟩
  obtain ⟨x,rfl⟩ := e.surjective y
  rw [← map_smul,← p]
  exact (e.apply_symm_apply _).symm

variable {n : Type} [DecidableEq n] [Fintype n] {H : Hall}

def SquareTest (A B : Matrix n n ℚ_[2]) : Prop :=
  ∃ (v : n → ℚ_[2]) (q : (n → ℚ_[2]) →ₗ[ℚ_[2]] (n → ℚ_[2]) →ₗ[ℚ_[2]] ℚ_[2]),
    q (B *ᵥ v) (B *ᵥ v) ≠ 0 ∧ q (A *ᵥ v) (A *ᵥ v) = q (B *ᵥ v) (B *ᵥ v)

omit [DecidableEq n] in
lemma SquareTest.sign {A B : Matrix n n ℚ_[2]} (q : SquareTest A B)
    (scalar : ∃ c : ℚ_[2], A = c • B) : A = B ∨ A = -B := by
  obtain ⟨v,Q,ne,e⟩ := q
  obtain ⟨c,rfl⟩ := scalar
  rw [smul_mulVec,map_smul,map_smul,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul,
    ← mul_assoc] at e
  have sq : c*c = 1 := mul_right_cancel₀ ne (e.trans (one_mul _).symm)
  rcases mul_self_eq_one_iff.mp sq with rfl|rfl <;> simp

theorem match_arithmetic (X Y : ArithmeticSystem 2 H n) {s : H.Mark}
    (inj : Function.Injective (H.eval s))
    (betti : ∀ q, X.betti s s q = Y.betti s s q)
    (sc : Scalars ℚ_[2] (sailAction X s))
    (square : ∀ r, SquareTest (X.tr s s r).val (Y.tr s s r).val) :
    ∃ (J : Hall) (f : Pass J H), f.ψ.Etale ∧ f.ψ.Finite ∧ f.lift J.zero = H.zero ∧
      Function.Surjective f.lift ∧ ∀ u v r, (X.pull f).tr u v r = (Y.pull f).tr u v r := by
  apply sign_cover
  intro r
  let t := ((H.rope s).symm.trans r).trans (H.rope s)
  have a := (square t).sign (scalar_arithmetic X Y inj betti sc t)
  have b (Z : ArithmeticSystem 2 H n) : Z.tr s s t = Z.onAnchor r := by
    unfold t
    rw [Z.tr_trans _ H.zero,Z.tr_trans _ H.zero,Z.tr_symm,Z.tr_rope,
      inv_one,one_mul,mul_one]
    rfl
  rwa [b,b] at a

end JSP1045.Prym
#print axioms JSP1045.Prym.match_arithmetic
