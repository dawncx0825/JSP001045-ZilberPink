import JSP1045.MarkHarvest
import OAI.NumberTheory.Transcendence.Geo.Limit.SNC
import OAI.NumberTheory.Transcendence.Geo.Limit.Examples
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Fibers

/-! Spreading the affine ambient realization, with a compatible projective
SNC compactification over the whole base. We use the approximation of
good pairs from Geo.Limit.SnPairSpec with the relative dimension and
affineness imposed at the same finite stage. -/
noncomputable section
namespace JSP1045.BettiFrame
open OAI.NumberTheory.Transcendence
open AlgebraicGeometry Spread Filter PeriodRelations.Premeasurement
open PeriodBounds.GeometricFamilies

private theorem spread_affine_snc {I : Type} [Preorder I] [IsDirectedOrder I] [Nonempty I]
    (S : Tower (WithTop I)) [S.Good] (P : SnPair (S.obj ⊤))
    (ha : IsAffineHom P.U.π) (r : ℕ) (hd : ∀ z, P.U.π.rdim z = r) :
    ∀ᶠ i : I in atTop, ∃ Q : SnPair (S.obj ↑i),
      IsAffineHom Q.U.π ∧ (∀ z, Q.U.π.rdim z = r) ∧
      Nonempty (SFT.Cart (S.map le_top) P.U Q.U) := by
  have fp : IsFP P.U.π := by constructor
  obtain ⟨c,l,⟨u⟩⟩ := (spread_obj S P.U fp).exists
  have hs := SnPairSpread.eventual u ⟨P,rfl⟩
  have hf := u.spread @IsAffineHom ha
  have hr := u.cartesian.spread_rdim u.lfp (· = r) (show Smooth P.U.π from inferInstance) hd
  refine From.start c (((hs.and (hf.and hr)).from_scope).mono fun i hci h => ?_)
  obtain ⟨⟨Q,e⟩,g,d⟩ := h ⊥
  change Q.U = l.val (Scope.of i hci) at e
  refine ⟨Q,?_⟩
  rw [e]
  exact ⟨g,d,⟨u.cart (show Scope.of i hci ≤ ⊤ from le_top)⟩⟩

/-- The relative smooth affine model can be chosen after adjoining any
prescribed finite set of coefficients to the rational numbers. -/
theorem spread_farm {k : Type} [Field k] [CharZero k] {s : k →+* ℂ}
    (F : Farm s) (coeff : Finset k) :
    ∃ (A : Subalgebra ℚ k) (_ : Algebra.FiniteType ℚ A) (Q : SNC A),
      (∀ a ∈ coeff, a ∈ A) ∧ Source (.single Q.U) ∧
      IsAffine Q.U.X ∧ (∀ z, Q.U.π.rdim z = F.d) ∧
      Nonempty (SFT.Cart (Sp.map A.val.toRingHom) F.A Q.U) := by
  have H := spread_affine_snc (RingTower.fg ℚ k).spec (compactSource F)
    (isAffineHom_of_isAffine F.A.π) F.d
    (fun z => ((F.X.openImm F.U).rdim_π z).trans (F.dim _))
  obtain ⟨i,⟨Q,h,d,c⟩,hi⟩ := (H.and (eventually_ge_atTop coeff)).exists
  let A := Algebra.adjoin ℚ (i : Set k)
  change SNC A at Q
  have : IsAffineHom Q.U.π := h
  exact ⟨A,RingTower.finiteType_fg ℚ k i,Q,
    fun _ hx => Algebra.subset_adjoin (hi hx), Or.inl ⟨Q,rfl⟩,
    isAffine_of_isAffineHom Q.U.π,d,c⟩

end JSP1045.BettiFrame
#print axioms JSP1045.BettiFrame.spread_farm
