import OAI.NumberTheory.Transcendence.Groups.Hodge.Sum
import JSP1045.MarkRail

/-! Comparison of an arbitrary flat geometric marking with a logarithmic
one on a single semiabelian fiber. Both directions use rational invertible
matrices. No alignment of an integral marking with our chosen basis of
the rationalized lattice is necessary. -/
noncomputable section
namespace JSP1045.BettiFrame.Family

open AlgebraicGeometry CategoryTheory Matrix Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Groups
open PeriodBounds.GeometricFamilies PeriodBounds.MarkedSystems
open Cell Geo MumfordTate

theorem dual_hom {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {M : MHS n} {N : MHS m} {U : Matrix m n ℚ}
    (h : M.IsHom N (U.map (algebraMap ℚ ℂ))) :
    N.dual.IsHom M.dual (Uᵀ.map (algebraMap ℚ ℂ)) := by
  refine ⟨fun _σ h => Matrix.ext fun _ _ => h _,?_,?_⟩
  · intro w
    rw [MHS.dual_W, MHS.dual_W, Submodule.map_le_iff_le_comap]
    have e := dotPerp_anti (h.map_W (-1-w))
    rw [dotPerp_map] at e
    exact e
  · intro p
    rw [MHS.dual_F, MHS.dual_F, Submodule.map_le_iff_le_comap]
    have e := dotPerp_anti (h.map_F (1-p))
    rw [dotPerp_map] at e
    exact e

variable [Geo.Mixed] [Resolution] [Geo.Extraction] [FrameMixed]
    {H : Hall} {X : Cell (SchFT H.A)} {s : H.Mark}
    {G : AGp (Sp ℂ)} (d : G.SemiData) {x : G.ratPt} {u : LieG G}
    (hu : G.exp q u = x)

include hu in
theorem vertical_comparison
    {f : Along (marked d x).cell X (Sp.map (H.loc s).toRingHom)} (hf : f.IsCart)
    {b : Basis (Option (Index G)) ℚ (X.HB (H.seat (H.loc s)) ℚ 1)}
    {M : MHS (Option (Index G))} (hM : FitsMHS _ b M) :
    ∃ U : GL (Option (Index G)) ℚ,
      M.dual.IsHom ((data d).homology.markedMHS u) (U.val.map (algebraMap ℚ ℂ)) ∧
      ((data d).homology.markedMHS u).IsHom M.dual (U⁻¹.val.map (algebraMap ℚ ℂ)) := by
  let e := hol_pt_comp (RingHom.id_comp (H.loc s).toRingHom)
  obtain ⟨c,hc,-⟩ := fiberFits hf e (cellBasis d hu)
  let T := glBetween ℚ b c
  have ht : Expresses T.val b c := b.formsBasis.expresses c.formsBasis
  have ht' := fits_shift (H := H) (x := H.loc s) rfl hM hc ht
  have hi := fits_shift (H := H) (x := H.loc s) rfl hc hM ht.inv
  rw [cellFrame_eq d hu]
  exact ⟨glDual T,dual_hom hi,dual_hom ht'⟩

omit [Geo.Mixed] [Resolution] [Geo.Extraction] [FrameMixed] in
theorem sum_surjection {m n k : Type} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] [Fintype k] [DecidableEq k] {M : MHS m} {N : MHS n}
    {U : Matrix n m ℚ} (h : M.IsHom N (U.map (algebraMap ℚ ℂ)))
    (su : Function.Surjective (U.map (algebraMap ℚ ℂ)).mulVecLin) (T : MHS k) :
    ∃ A : Matrix n (m ⊕ k) ℂ, Function.Surjective A.mulVecLin ∧ (M.sum T).IsHom N A := by
  let A := (fromCols U (0 : Matrix n k ℚ)).map (algebraMap ℚ ℂ)
  have eq (v : m ⊕ k → ℂ) :
      A.mulVecLin v = (U.map (algebraMap ℚ ℂ)).mulVecLin (v ∘ Sum.inl) := by
    have he : A = fromCols (U.map (algebraMap ℚ ℂ)) (0 : Matrix n k ℂ) := by
      ext i j
      cases j <;> simp [A]
    rw [he, mulVecLin_apply, fromCols_mulVec, zero_mulVec, add_zero]
    rfl
  refine ⟨A,?_,fun _σ h => Matrix.ext fun _ _ => h _,?_,?_⟩
  · intro y
    obtain ⟨x,rfl⟩ := su y
    exact ⟨Sum.elim x 0, eq _⟩
  · intro w
    rintro _ ⟨v,hv,rfl⟩
    exact h.map_W w ⟨_, (mem_sumSub.mp hv).1, (eq v).symm⟩
  · intro p
    rintro _ ⟨v,hv,rfl⟩
    exact h.map_F p ⟨_, (mem_sumSub.mp hv).1, (eq v).symm⟩

include hu in
theorem vertical_augmented
    {f : Along (marked d x).cell X (Sp.map (H.loc s).toRingHom)} (hf : f.IsCart)
    {b : Basis (Option (Index G)) ℚ (X.HB (H.seat (H.loc s)) ℚ 1)}
    {M : MHS (Option (Index G))} (hM : FitsMHS _ b M)
    {k : Type} [Fintype k] [DecidableEq k] (T : MHS k) :
    ∃ A : Matrix (Option (Index G)) (Option (Index G) ⊕ k) ℂ,
      Function.Surjective A.mulVecLin ∧
      (M.dual.sum T).IsHom ((data d).homology.markedMHS u) A := by
  obtain ⟨B,h,-⟩ := vertical_comparison d hu hf hM
  refine sum_surjection h ?_ T
  let C := GeneralLinearGroup.map (algebraMap ℚ ℂ) B
  intro y
  refine ⟨C⁻¹.val *ᵥ y,?_⟩
  change C.val *ᵥ C⁻¹.val *ᵥ y = y
  rw [mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec]

end JSP1045.BettiFrame.Family
#print axioms JSP1045.BettiFrame.Family.vertical_comparison

#print axioms JSP1045.BettiFrame.Family.vertical_augmented
