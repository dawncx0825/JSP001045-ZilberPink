import JSP1045.PrymDivPivot

/-! Termination by the inverse determinant. At every nontrivial
elementary modification the bound on its pole order drops by one. -/
noncomputable section
set_option maxHeartbeats 145000
namespace JSP1045.Prym.Lattice
open Matrix Filter Topology
open OAI.NumberTheory.Transcendence OAI.AlgebraicGeometry.ZilberPink
open Coefficients FlagGeneration.LogLattice
open scoped Matrix.Norms.Operator

variable {A n : Type} [CommRing A] [DecidableEq n] [Fintype n]
    {t : A} {σ : A →+* ℂ} {e : ℂ → A →+* ℂ} {κ : n → ℤ}
    {F : ℂ → Matrix n n ℂ} {R : Matrix n n ℂ}

def Bound (F : ℂ → Matrix n n ℂ) (k : ℕ) :=
  ∃ (f : ℂ → ℂ) (a : ℂ), Tendsto f high (𝓝 a) ∧ ∀ᶠ z in high, (F z).det * f z = q z ^ k

lemma det_lim (r : Reg F R) : Tendsto (fun z => (F z).det) high (𝓝 R.det) :=
  (continuous_id.matrix_det.tendsto _).comp r.tends

lemma Bound.zero (b : Bound F 0) (r : Reg F R) : IsUnit R := by
  obtain ⟨f,a,hf,h⟩ := b
  have e : R.det * a = 1 := tendsto_nhds_unique ((det_lim r).mul hf)
    (tendsto_const_nhds.congr' (h.mono fun _ hx => (pow_zero _).symm.trans hx.symm))
  exact (isUnit_iff_isUnit_det _).mpr (isUnit_of_mul_isUnit_left (show IsUnit (R.det*a) from e.symm ▸ isUnit_one))

lemma Bound.step {k : ℕ} (b : Bound F (k+1)) (u : Axis t σ e) (j : n) (v : n → A)
    (hn : σ (v j) ≠ 0) : Bound (change e (pivot t j v) 1 F) k := by
  obtain ⟨f,a,cf,hf⟩ := b
  have cv := (u.regular (v j)).tends
  refine ⟨fun z => f z / e z (v j),_,cf.div cv hn,?_⟩
  filter_upwards [hf,u.time,cv.eventually_ne hn] with z hz et nz
  have det : ((pivot t j v).map (e z)).det = q z ^ (Fintype.card n-1) * e z (v j) := by
    rw [← RingHom.mapMatrix_apply,← RingHom.map_det,pivot_det,map_mul,map_pow,et]
  have one : 0 < Fintype.card n := Fintype.card_pos_iff.mpr ⟨j⟩
  rw [change,pow_one,det_smul,det_mul,det,inv_pow]
  apply mul_left_cancel₀ (pow_ne_zero (Fintype.card n) (q_ne z))
  rw [← _root_.mul_assoc,← _root_.mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ (q_ne z)),one_mul]
  calc
    _ = (q z ^ (Fintype.card n - 1)) * ((F z).det * f z) := by field_simp
    _ = _ := by
      rw [hz,← pow_add,← pow_add,show Fintype.card n - 1 + (k+1) = Fintype.card n + k by omega]

def Prepared (t : A) (σ : A →+* ℂ) (e : ℂ → A →+* ℂ)
    (κ : n → ℤ) (F : ℂ → Matrix n n ℂ) :=
  ∃ (D : Matrix n n A) (m l : ℕ) (a : A) (R : Matrix n n ℂ),
    σ a ≠ 0 ∧ D.det = t^l * a ∧ ShiftGE κ κ 0 D ∧
    Reg (change e D m F) R ∧ Saturated σ R

lemma prepare_identity (t : A) (e : ℂ → A →+* ℂ) (κ : n → ℤ)
    (r : Reg F R) (s : Saturated σ R) : Prepared t σ e κ F :=
  ⟨1,0,0,1,R,by simp,by simp,ShiftGE.one,by rwa [change_one],s⟩

theorem saturate (u : Axis t σ e) (κ : n → ℤ) (h : Ext F) {k : ℕ}
    (b : Bound F k) : Prepared t σ e κ F := by
  induction k generalizing F with
  | zero =>
    obtain ⟨R,r⟩ := h
    exact prepare_identity t e κ r (.unit (b.zero r))
  | succ k ih =>
    obtain ⟨R,r⟩ := h
    by_cases s : Saturated σ R
    · exact prepare_identity t e κ r s
    obtain ⟨j,v,hv,bk,van⟩ := find_pivot κ s u.zero
    obtain ⟨D,m,l,a,G,ha,det,ge,fg,sg⟩ := ih (divide u r van) (b.step u j v hv)
    rw [change_comp] at fg
    refine ⟨pivot t j v * D,1+m,Fintype.card n - 1+l,(v j)*a,G,
      by rw [map_mul];exact mul_ne_zero hv ha,?_,bk.mul_zero ge,fg,sg⟩
    rw [det_mul,det,pivot_det,pow_add]
    ring

end JSP1045.Prym.Lattice
#print axioms JSP1045.Prym.Lattice.saturate
