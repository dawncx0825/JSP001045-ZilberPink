import JSP1045.MarkFamily
import JSP1045.PanelGauge

/-! Rational surjections from a changed Betti frame, with arbitrary
additional summands. The geometric source need not have the same index type
as the Betti lattice of the group in a conjugate fiber. -/
noncomputable section
namespace JSP1045.BettiFrame.Family
open AlgebraicGeometry CategoryTheory Matrix Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Groups
open PeriodBounds.GeometricFamilies PeriodBounds.MarkedSystems
open Cell Geo MumfordTate SFT PanelGauge

variable {n : Type} [Fintype n] [DecidableEq n]

theorem moved_sum {l k : Type} [Fintype l] [DecidableEq l] [Fintype k] [DecidableEq k]
    {M : MHS n} {N : MHS l} {A : Matrix l n ℚ}
    (h : M.IsHom N (A.map (algebraMap ℚ ℂ)))
    (hs : Function.Surjective (A.map (algebraMap ℚ ℂ)).mulVecLin)
    (C : GL n ℚ) (T : MHS k) :
    ∃ B : Matrix l (n ⊕ k) ℂ, Function.Surjective B.mulVecLin ∧ ((move M C).sum T).IsHom N B := by
  let U := A * C⁻¹.val
  let D := GeneralLinearGroup.map (algebraMap ℚ ℂ) C
  have eq (v : n → ℂ) :
      (U.map (algebraMap ℚ ℂ)).mulVecLin (D.val.mulVecLin v) =
      (A.map (algebraMap ℚ ℂ)).mulVecLin v := by
    simp only [mulVecLin_apply,mulVec_mulVec,U,D]
    change ((A * C⁻¹.val).map (algebraMap ℚ ℂ) * C.val.map (algebraMap ℚ ℂ)) *ᵥ v = _
    rw [← Matrix.map_mul, Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, Matrix.mul_one]
  refine sum_surjection (M := move M C) (U := U) ?_ ?_ T
  · refine ⟨fun _σ h => Matrix.ext fun _ _ => h _,?_,?_⟩
    · rintro i _ ⟨_,⟨v,hv,rfl⟩,rfl⟩
      exact h.map_W i ⟨v,hv,(eq v).symm⟩
    · rintro i _ ⟨_,⟨v,hv,rfl⟩,rfl⟩
      exact h.map_F i ⟨v,hv,(eq v).symm⟩
  · intro y
    obtain ⟨v,rfl⟩ := hs y
    exact ⟨_,eq v⟩

private theorem matrix_surj {l E : Type} [Fintype l] [DecidableEq l]
    [AddCommGroup E] [Module ℚ E] (b : Basis n ℚ E) (c : Basis l ℚ E) :
    Function.Surjective ((b.toMatrix c)ᵀ.map (algebraMap ℚ ℂ)).mulVecLin := by
  intro v
  refine ⟨((c.toMatrix b)ᵀ.map (algebraMap ℚ ℂ)) *ᵥ v, ?_⟩
  rw [mulVecLin_apply, mulVec_mulVec, ← Matrix.map_mul, ← Matrix.transpose_mul,
    Basis.toMatrix_mul_toMatrix_flip, transpose_one, Matrix.map_one, one_mulVec] <;> simp

variable [Geo.Mixed] [FrameMixed] [Resolution] [Geo.Extraction]
    {H : Hall} {G : AGp (Sp ℂ)} {d : G.SemiData} {P : SNC H.A}
    {y : Option (Fin 1) → (base (Sp H.A) ⟶ P.U)}
    {s : H.Mark} {x : G.ratPt} {u : LieG G}

theorem Presents.moved_compat (h : Presents d P y s x) (hu : G.exp q u = x)
    {b : Basis n ℚ ((P.U.markCell y).HB (H.seat (H.loc s)) ℚ 1)}
    {M : MHS n} (hM : FitsMHS _ b M) (C : GL n ℚ)
    {k : Type} [Fintype k] [DecidableEq k] (T : MHS k) :
    ∃ A : Matrix (Option (Index G)) (n ⊕ k) ℂ, Function.Surjective A.mulVecLin ∧
      ((move M.dual C).sum T).IsHom ((data d).homology.markedMHS u) A := by
  obtain ⟨f,hf⟩ := h.cart
  let e := hol_pt_comp (RingHom.id_comp (H.loc s).toRingHom)
  obtain ⟨c,hc,-⟩ := fiberFits hf e (cellBasis d hu)
  have ht : Expresses (b.toMatrix c) c b := Expresses.basis ..
  have hi := fits_shift (H := H) (x := H.loc s) rfl hc hM ht
  rw [cellFrame_eq d hu]
  refine moved_sum (dual_hom hi) ?_ C T
  exact matrix_surj b c

end JSP1045.BettiFrame.Family
#print axioms JSP1045.BettiFrame.Family.Presents.moved_compat
