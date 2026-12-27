import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.Neighborhoods
import OAI.NumberTheory.Transcendence.Arith.Local.Frob
import OAI.NumberTheory.Transcendence.Arith.Local.Adic
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! The valuation ring of an algebraic closure of Qp, with
a lift of geometric Frobenius fixing a prescribed number field. -/
noncomputable section
set_option maxHeartbeats 24000
namespace JSP1045.FrobWeight
open OAI.NumberTheory.Transcendence Arith Arith.Local
  PeriodRelations.FinitePlaces.EtaleRealization
open IsLocalRing

variable {p : ℕ} [Fact p.Prime] (i : Qpbar p ≃+* ℂ)
    (E : IntermediateField ℚ ℂ) [NumberField E]

abbrev local_map : integers (Qpbar p) →+* ℂ :=
  i.toRingHom.comp (integers (Qpbar p)).subtype

lemma local_val : IsVal p (local_map i) where
  closed := inferInstance
  inj := i.injective.comp Subtype.val_injective
  val x := by
    obtain ⟨y,rfl⟩ := i.surjective x
    rcases (integers (Qpbar p)).mem_or_inv_mem y with hy|hy
    · exact Or.inl ⟨⟨y,hy⟩,rfl⟩
    · exact Or.inr ⟨⟨y⁻¹,hy⟩,map_inv₀ i y⟩
  nonunit := fun h => (norm_p_integers_lt_one p (Qpbar p)).ne (isUnit_iff_norm.mp h)
  radical x hx := by
    have hx' : ‖x‖ < 1 := mem_maximalIdeal_iff_norm.mp hx
    obtain ⟨m,hm⟩ := exists_pow_lt_of_lt_one
      (show 0 < ‖(p : integers (Qpbar p))‖ by rw [norm_p_integers p]; exact inv_pos.mpr (Nat.cast_pos.mpr (Fact.out : p.Prime).pos)) hx'
    exact ⟨m,dvd_iff_norm_le.mpr (by rw [norm_pow]; exact hm.le)⟩

theorem local_frobenius :
    ∃ (n : ℕ) (σ : ℂ ≃ₐ[E] ℂ) (τ : integers (Qpbar p) →+* integers (Qpbar p)),
      0 < n ∧ (∀ x, local_map i (τ x) = σ (local_map i x)) ∧
      ∀ x, residue _ (τ x) ^ (p^n) = residue _ x := by
  let u : qbar →+* Qpbar p := i.symm.toRingHom.comp qbar.val.toRingHom
  obtain ⟨g,hg,hf⟩ := exists_geoFrobAt E u
  let s := (i.symm.trans g.toRingEquiv).trans i
  have hs (a : E) : s (algebraMap E ℂ a) = algebraMap E ℂ a := by
    have h := (mem_GK E).mp ((mem_localGal E u).mp hg) (inclQbar E a) a.property
    have he := resQ_apply u g (inclQbar E a)
    rw [h] at he
    change i (g (u (inclQbar E a))) = (a : ℂ)
    rw [← he]
    exact i.apply_symm_apply a
  let τ := (MulSemiringAction.toRingAut (GQp p) (integers (Qpbar p)) g).toRingHom
  refine ⟨resDeg E u,{ s with commutes' := hs },τ,resDeg_pos E u,?_,?_⟩
  · intro x
    change i (g x) = i (g (i.symm (i x)))
    rw [i.symm_apply_apply]
  · intro x
    rw [← resCard_eq_pow]
    have hw := isGeoFrob_iff_res.mp hf (residue _ x)
    rw [← ResidueField.residue_smul] at hw
    exact hw

end JSP1045.FrobWeight
#print axioms JSP1045.FrobWeight.local_frobenius
