import JSP1045.PinkThetaGauge

/-! At principal level 2N² the finite-character formula carries no
character-dependent phases. -/
noncomputable section
namespace JSP1045.Jacobi
open Matrix OAI.NumberTheory.Transcendence Exponential.Siegel
open scoped Matrix.Norms.Elementwise
variable {g N : ℕ} {τ : Mat g}

def Deep {ι : Type} (N : ℕ) (u : ι → ℂ) := ∃ v : ι → ℤ, u = (2 * N : ℂ) • iv ℂ v

theorem Deep.integral {ι : Type} {u : ι → ℂ} (a : Deep N u) : ∃ v, u = iv ℂ v := by
  obtain ⟨v,rfl⟩ := a
  refine ⟨(2 * (N:ℤ)) • v,?_⟩
  rw [iv_zsmul]; push_cast; rfl

theorem Deep.dot {ι : Type} [Fintype ι] {u v : ι → ℂ} (a : Deep N v) (l : Level N u) :
    expi (u ⬝ᵥ v) = 1 := by
  obtain ⟨x,hx⟩ := l
  obtain ⟨y,rfl⟩ := a
  rw [← expi_two_int (x ⬝ᵥ y),← iv_dot,← hx,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,smul_eq_mul,mul_assoc]

theorem Deep.fst {u : Vect g} (a : Deep N u) : Deep N (fstV u) := by
  obtain ⟨x,rfl⟩ := a
  exact ⟨fstV x,rfl⟩
theorem Deep.snd {u : Vect g} (a : Deep N u) : Deep N (sndV u) := by
  obtain ⟨x,rfl⟩ := a
  exact ⟨sndV x,rfl⟩

theorem Deep.sign {u v : Vect g} (a : Deep N v) (l : Level N u) :
    expi (signQ (u + v)) = expi (signQ u) := by
  obtain ⟨m,hm⟩ := a.integral
  have t : Level N v := hm ▸ level_iv m
  rw [signQ,signQ,fstV_add,sndV_add,add_dotProduct,dotProduct_add,expi_add,
    dotProduct_comm (fstV v),a.fst.dot (l.snd.add t.snd),expi_add,a.snd.dot l.fst,
    mul_one,mul_one]

theorem Deep.char {u v : Vect g} (a : Deep N v) (l : Level N u) (τ : Mat g) (w : Vect g) :
    thetaF (u + v) τ w = thetaF u τ w := by
  obtain ⟨m,hm⟩ := a.integral
  have e := a.snd.dot l.fst
  rw [hm] at e
  rw [hm,thetaF_shift_int,dotProduct_add,expi_add]
  change expi (fstV u ⬝ᵥ sndV (iv ℂ m)) * expi (fstV u ⬝ᵥ sndV (iv ℂ m)) * _ = _
  rw [e,one_mul,one_mul]

def Principal (N : ℕ) (P : Gamma g) :=
  ∃ L : Matrix (Idx g) (Idx g) ℤ, P.val = 1 + (2 * (N:ℤ)^2) • L

theorem Principal.moves {P : Gamma g} (a : Principal N P) {u : Vect g} (l : Level N u) :
    ∃ v, Deep N v ∧ P.mx ℂ *ᵥ u = u + v := by
  obtain ⟨L,e⟩ := a
  obtain ⟨x,hx⟩ := l
  refine ⟨_,⟨L *ᵥ x,rfl⟩,?_⟩
  rw [Gamma.mx,e,ix_add,ix_one,ix_zsmul,add_mulVec,one_mulVec,smul_mulVec,iv_mulVec,
    ← hx,mulVec_smul,smul_smul]
  push_cast
  rw [pow_two,← mul_assoc]

end JSP1045.Jacobi
#print axioms JSP1045.Jacobi.Principal.moves
#print axioms JSP1045.Jacobi.Deep.sign
#print axioms JSP1045.Jacobi.Deep.char
