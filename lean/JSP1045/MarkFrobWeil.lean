import JSP1045.MarkFrobRefine
import JSP1045.MarkWeightCoordinates

/-! Reduction of relative H¹ purity to smooth projective H¹, fixed
marked points, and the Tate action on the boundary quotient. -/
noncomputable section
namespace JSP1045.FrobWeight

open Matrix Polynomial
open OAI.NumberTheory.Transcendence Groups PeriodBounds PeriodRelations.EffectivePlaces

variable {n m r : Type} [Fintype n] [Fintype m] [Fintype r]
  [DecidableEq n] [DecidableEq m] [DecidableEq r]
  {M : MHS n} {F : GL n ℂ} {G : Matrix m m ℂ} {D : Matrix r r ℂ} {q : ℕ}
  {U : Matrix m n ℂ} {V : Matrix m r ℂ}

private lemma intertwine {A : Matrix n n ℂ} (h : U * A = G * U) (p : Polynomial ℂ) :
    U * aeval A p = aeval G p * U := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [aeval_C,aeval_C,Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,
      Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one]
  | add p s hp hs => rw [map_add,map_add,Matrix.mul_add,Matrix.add_mul,hp,hs]
  | monomial k a ih =>
    rw [pow_succ,← mul_assoc,map_mul (aeval A),map_mul (aeval G),aeval_X,aeval_X,← Matrix.mul_assoc,
      ih,Matrix.mul_assoc,Matrix.mul_assoc,h]

theorem relative_of_compact
    (weights : ∀ (w : ℤ) (v : n → ℂ), v ∈ M.W w ↔
      (w < 0 → v = 0) ∧ (w = 0 → U *ᵥ v = 0) ∧ (w = 1 → ∃ z, V *ᵥ z = U *ᵥ v))
    (hu : U * F.val = G * U) (hv : V * D = G * V)
    (pure : PurePoly q 1 D.charpoly)
    (points : ∀ x, U *ᵥ x = 0 → F.val *ᵥ x = x)
    (boundary : ∀ y, ∃ z, V *ᵥ z = G *ᵥ y - (q:ℂ) • y) :
    Relative q M F := by
  have zero (v) : v ∈ M.W 0 ↔ U *ᵥ v = 0 := by simp [weights]
  have one (v) : v ∈ M.W 1 ↔ ∃ z, V *ᵥ z = U *ᵥ v := by simp [weights]
  constructor
  · ext x
    simp [weights]
  · ext x
    norm_num [weights]
  · exact fun v hv => points _ ((zero _).mp hv)
  · intro v h
    obtain ⟨z,hz⟩ := (one _).mp h
    refine (one _).mpr ⟨D *ᵥ z,?_⟩
    rw [mulVec_mulVec,mulVec_mulVec,hu,hv,← mulVec_mulVec,← mulVec_mulVec,hz]
  · refine ⟨D.charpoly,D.charpoly_monic,fun z hz => ?_,fun v h => ?_⟩
    · simpa only [RingHom.id_apply,zpow_one] using (pure.weighs hz).norm_sq (RingHom.id ℂ)
    · obtain ⟨z,hz⟩ := (one _).mp h
      rw [zero,mulVec_mulVec,intertwine hu,← mulVec_mulVec,← hz,mulVec_mulVec,
        ← intertwine hv,Matrix.aeval_self_charpoly,Matrix.mul_zero,zero_mulVec]
  · intro v
    rw [one,mulVec_sub,mulVec_mulVec,hu,← mulVec_mulVec,mulVec_smul]
    push_cast
    exact boundary _

open AlgebraicGeometry CategoryTheory Cell Module PeriodBounds.GeometricFamilies

theorem frobenius_of_compact [Geo.Mixed] {A : Type} [CommRing A]
    (P : SNC A) {Y : SchFT A} [Smooth Y.π] [IsProjective Y.π]
    (j : Y ⟶ P.U) (t : A →+* ℂ)
    {b : Basis n ℚ ((pair j).HB (Sp.pt t) ℚ 1)}
    {c : Basis m ℚ ((single P.U).HB (Sp.pt t) ℚ 1)}
    {d : Basis r ℚ ((single P.bar).HB (Sp.pt t) ℚ 1)}
    {u : Matrix m n ℚ} {v : Matrix m r ℚ}
    (hbu : Expresses u (pullB (Sp.pt t) ℚ 1 (inCone (singleMap j)) ∘ b) c)
    (hbv : Expresses v (pullB (Sp.pt t) ℚ 1 (singleMap P.j) ∘ d) c)
    (hM : FitsMHS _ b M)
    (hu : u.map (algebraMap ℚ ℂ) * F.val = G * u.map (algebraMap ℚ ℂ))
    (hv : v.map (algebraMap ℚ ℂ) * D = G * v.map (algebraMap ℚ ℂ))
    (pure : PurePoly q 1 D.charpoly)
    (points : ∀ x, u.map (algebraMap ℚ ℂ) *ᵥ x = 0 → F.val *ᵥ x = x)
    (boundary : ∀ y, ∃ z, v.map (algebraMap ℚ ℂ) *ᵥ z = G *ᵥ y - (q:ℂ) • y) :
    Frobenius q M F :=
  (relative_of_compact (BettiFrame.Family.weight_coordinates P j t hbu hbv hM)
    hu hv pure points boundary).frobenius

end JSP1045.FrobWeight
#print axioms JSP1045.FrobWeight.frobenius_of_compact
