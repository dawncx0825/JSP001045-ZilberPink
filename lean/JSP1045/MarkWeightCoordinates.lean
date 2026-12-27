import JSP1045.MarkRelativeWeight
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Fibers
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Expresses
import OAI.NumberTheory.Transcendence.Lefschetz.CoeffB
import OAI.NumberTheory.Transcendence.Geo.Proj.BaseChange

/-! The weight filtration of relative H¹ in arbitrary transported Betti
coordinates is read off from two rational pullback matrices. -/
noncomputable section
namespace JSP1045.BettiFrame.Family

open OAI.NumberTheory.Transcendence
open AlgebraicGeometry CategoryTheory Cell Groups Matrix Module
open PeriodBounds.GeometricFamilies

variable {A : Type} [CommRing A] {X Y : Cell (SchFT A)}
  {x : (Sp A).pt ℂ} {n m l : Type} [Fintype n] [Fintype m] [Fintype l]

lemma betti_eq_of_expresses {i : ℤ} {b : Basis n ℚ (X.HB x ℚ i)}
    {c : Basis m ℚ (Y.HB x ℚ i)} {f : Y ⟶ X} {U : Matrix m n ℚ}
    (e : Expresses U (pullB x ℚ i f ∘ b) c) (v : n → ℂ) :
    betti c (U.map (algebraMap ℚ ℂ) *ᵥ v) = pullB x ℂ i f (betti b v) := by
  have h := (e.mapₛₗ (Y.coeffB x i (algebraMap ℚ ℂ))).congr_left
    (fun j => coeffB_pullB x i f (algebraMap ℚ ℂ) (b j))
  simp only [betti, Fintype.linearCombination_apply, map_sum, map_smul]
  exact (h.mulVec v).symm

section
variable [HBFinite]

lemma betti_bijective {i : ℤ} (b : Basis n ℚ (X.HB x ℚ i)) :
    Function.Bijective (betti b) :=
  (((X.castBasis x i ℚ ℂ b).formsBasis).congr
    (X.castBasis_apply x i ℚ ℂ b)).bijective_linearCombination

end

variable [Geo.Mixed] [DecidableEq n]
local notation "σC" => RingHom.id ℂ

theorem weight_coordinates (P : SNC A) {D : SchFT A} [Smooth D.π] [IsProjective D.π]
    (j : D ⟶ P.U) (t : A →+* ℂ) {M : MHS n}
    {b : Basis n ℚ ((pair j).HB (Sp.pt t) ℚ 1)}
    {c : Basis m ℚ ((single P.U).HB (Sp.pt t) ℚ 1)}
    {d : Basis l ℚ ((single P.bar).HB (Sp.pt t) ℚ 1)}
    {U : Matrix m n ℚ} {V : Matrix m l ℚ}
    (hu : Expresses U (pullB (Sp.pt t) ℚ 1 (inCone (singleMap j)) ∘ b) c)
    (hv : Expresses V (pullB (Sp.pt t) ℚ 1 (singleMap P.j) ∘ d) c)
    (hM : FitsMHS _ b M) (w : ℤ) (v : n → ℂ) :
    v ∈ M.W w ↔
      (w < 0 → v = 0) ∧ (w = 0 → U.map (algebraMap ℚ ℂ) *ᵥ v = 0) ∧
        (w = 1 → ∃ z, V.map (algebraMap ℚ ℂ) *ᵥ z = U.map (algebraMap ℚ ℂ) *ᵥ v) := by
  let a := Sp.map t
  have e : a.pt (Sp.pt σC) = Sp.pt t := by simp [a]
  have : IsProjective (D.baseChange a).π := IsProjective.of_isPullback (D.cart a).pb inferInstance
  have : Smooth (D.baseChange a).π := MorphismProperty.of_isPullback (D.cart a).pb (inferInstanceAs (Smooth D.π))
  let p := Along.pairCart _ _ _ _ (SFT.comm_baseChange j a)
  let r := Along.singleCart (P.U.cart a)
  let s := Along.singleCart (P.bar.cart a)
  let q := (r.pullB ℂ 1 e).comp (betti c)
  have qi : Function.Injective q :=
    ((Along.isCart_singleCart _).bijective_pullB ℂ 1 e).injective.comp (betti_bijective c).injective
  have ss : Function.Surjective ((s.pullB ℂ 1 e).comp (betti d)) :=
    ((Along.isCart_singleCart _).bijective_pullB ℂ 1 e).surjective.comp (betti_bijective d).surjective
  have he : forgetB (Sp.pt σC) ℂ 1 (j.baseChange a) (p.pullB ℂ 1 e (betti b v)) =
      q (U.map (algebraMap ℚ ℂ) *ᵥ v) := by
    rw [LinearMap.comp_apply, betti_eq_of_expresses hu]
    exact (Along.comm_inCone _ _ _ _ (Along.comm_singleCart
      (SFT.comm_baseChange j a))).pullB ℂ 1 e _
  have hf (z : l → ℂ) : pullB (Sp.pt σC) ℂ 1 (singleMap (P.baseChange a).j)
      (((s.pullB ℂ 1 e).comp (betti d)) z) = q (V.map (algebraMap ℚ ℂ) *ᵥ z) := by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, betti_eq_of_expresses hv]
    exact (Along.comm_singleCart (SFT.comm_baseChange P.j a)).pullB ℂ 1 e _
  rw [(hM σC p e (Along.isCart_pairCart _)).1 w, Submodule.mem_comap,
      LinearMap.comp_apply]
  by_cases hn : w < 0
  · rw [W_bot_of_neg _ _ _ _ hn]
    simp [hn, show w ≠ 0 by omega, show w ≠ 1 by omega]
    have inj : Function.Injective (p.pullB ℂ 1 e) :=
      ((Along.isCart_pairCart (SFT.comm_baseChange j a)).bijective_pullB ℂ 1 e).injective
    rw [← map_zero (p.pullB ℂ 1 e), inj.eq_iff,
      ← map_zero (betti b), (betti_bijective b).injective.eq_iff]
  have h0 : 0 ≤ w := le_of_not_gt hn
  by_cases hz : w = 0
  · subst w
    rw [relative_weight_zero σC (P.baseChange a) (j.baseChange a), he,
      ← map_zero q, qi.eq_iff]
    simp
  by_cases ho : w = 1
  · subst w
    rw [relative_weight_one σC (P.baseChange a) (j.baseChange a), he]
    simp only [show ¬ (1 : ℤ) < 0 by omega, one_ne_zero, false_implies, forall_const, true_and]
    constructor
    · rintro ⟨y,hy⟩
      obtain ⟨z,rfl⟩ := ss y
      exact ⟨z,qi ((hf z).symm.trans hy)⟩
    · rintro ⟨z,hz⟩
      exact ⟨_, (hf z).trans (congrArg q hz)⟩
  rw [relative_weight_nonneg σC (P.baseChange a) (j.baseChange a) h0,
    W_top_of_amp _ _ _ _ _ 1 (fun _ => by simp) (by omega)]
  simp [hz,ho,hn]

end JSP1045.BettiFrame.Family
#print axioms JSP1045.BettiFrame.Family.weight_coordinates

