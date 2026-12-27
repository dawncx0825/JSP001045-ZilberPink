/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math (OpenAI and contributors).
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/
OAI/NumberTheory/Transcendence/PeriodRelations/Adelic/Surface/Supplement/BaseChange.lean
  and PeriodSystems/FilteredComparison/BaseChange.lean
Changes for JSP1045. Specialize to cells on smooth affine parameter spaces.
-/
import JSP1045.MarkLogFrame
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.SpreadDescent.GenericPaths
import OAI.NumberTheory.Transcendence.Geo.Point.Residue
import OAI.NumberTheory.Transcendence.Geo.Cx.RBCExact
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.ConstantRank
import OAI.NumberTheory.Transcendence.GeometricPeriods.PeriodBase.Bases

noncomputable section
namespace JSP1045.BettiFrame.LogModel
open OAI.NumberTheory.Transcendence
open PeriodBounds.MarkedSystems AlgebraicGeometry CategoryTheory Module Function

section

variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
variable {ι : Type} {z : ι → V} {r : R}

abbrev SpansAfter (z : ι → V) (r : R) : Prop :=
  ∀ x : V, r • x ∈ Submodule.span R (Set.range z)

open TensorProduct

private lemma annihilator_via_dual [Module.Finite R V] (σ : R →+* ℂ)
    (h : ∀ f : V →ₛₗ[σ] ℂ, f = 0) :
    ∃ r, σ r ≠ 0 ∧ ∀ x : V, r • x = 0 := by
  let p : PrimeSpectrum R := ⟨RingHom.ker σ, RingHom.ker_isPrime σ⟩
  suffices p ∉ Module.support R V by
    obtain ⟨r,hr,hp⟩ := SetLike.not_le_iff_exists.mp
      (mt Module.mem_support_iff_of_finite.mpr this)
    exact ⟨r,hp,Module.mem_annihilator.mp hr⟩
  have : p.asIdeal.IsPrime := p.isPrime
  let K := p.asIdeal.ResidueField
  let e : K →+* ℂ := Ideal.ResidueField.lift p.asIdeal σ le_rfl
    (fun _ h => isUnit_iff_ne_zero.mpr h)
  have comm (a : R) : e (algebraMap R K a) = σ a := Ideal.ResidueField.lift_algebraMap ..
  let b := Module.Free.chooseBasis K (K ⊗[R] V)
  have zero (x : V) : (1 : K) ⊗ₜ[R] x = 0 := by
    apply b.repr.injective; ext i
    rw [map_zero, Finsupp.zero_apply]
    apply_fun e
    · let l := ((b.coord i).restrictScalars R).comp (TensorProduct.mk R K V 1)
      let a : V →ₛₗ[σ] ℂ :=
        { toFun := fun y => e (l y)
          map_add' := by intros; simp
          map_smul' := by intro r y; rw [map_smul, Algebra.smul_def, map_mul, comm]; rfl }
      rw [map_zero]
      exact LinearMap.congr_fun (h a) x
    · exact e.injective
  rw [mem_support_iff_nontrivial_residueField_tensorProduct, not_nontrivial_iff_subsingleton]
  apply subsingleton_of_forall_eq 0
  intro x
  induction x with
  | add _ _ a b => rw [a,b,add_zero]
  | tmul a x =>
    rw [← mul_one a, ← smul_eq_mul, ← smul_tmul', zero, smul_zero]

lemma spans_after {W : Type} [AddCommGroup W] [Module ℂ W] [Module.Finite R V]
    {σ : R →+* ℂ} {f : V → W} (bc : IsBC σ f)
    (span : Submodule.span ℂ (Set.range (f ∘ z)) = ⊤) :
    ∃ r, σ r ≠ 0 ∧ SpansAfter z r := by
  let S := Submodule.span R (Set.range z)
  have h (l : V ⧸ S →ₛₗ[σ] ℂ) : l = 0 := by
    let a := l.comp S.mkQ
    have van : ⊤ ≤ LinearMap.ker (bc.lift a) := by
      rw [← span, Submodule.span_le]
      rintro _ ⟨i,rfl⟩
      have : S.mkQ (z i) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span ⟨i,rfl⟩)
      exact (bc.lift_apply a _).trans ((congrArg l this).trans (map_zero _))
    ext x
    exact (bc.lift_apply a x).symm.trans (van trivial)
  obtain ⟨r,hr,v⟩ := annihilator_via_dual σ h
  exact ⟨r,hr, fun x => (Submodule.Quotient.mk_eq_zero S).mp (v (S.mkQ x))⟩

variable {S W : Type} [CommRing S] [AddCommGroup W] [Module S W]

lemma SpansAfter.base (h : SpansAfter z r) {τ : R →+* S} {f : V → W}
    (bc : IsBC τ f) (hr : IsUnit (τ r)) :
    Submodule.span S (Set.range (f ∘ z)) = ⊤ := by
  let T := Submodule.span S (Set.range (f ∘ z))
  let := τ.toAlgebra
  have forward : ∀ v ∈ Submodule.span R (Set.range z), f v ∈ T := by
    intro v hv
    change bc.linearMap v ∈ T
    induction hv using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨i,rfl⟩ := h
      exact Submodule.subset_span ⟨i,rfl⟩
    | zero => rw [map_zero]; exact T.zero_mem
    | add _ _ _ _ h k => rw [map_add]; exact T.add_mem h k
    | smul _ _ _ h => rw [LinearMap.map_smulₛₗ]; exact T.smul_mem _ h
  apply top_unique
  rw [← bc.span_range, Submodule.span_le]
  rintro _ ⟨v,rfl⟩
  have a := forward _ (h v)
  rw [bc.map_smul] at a
  exact (T.smul_mem_iff_of_isUnit hr).mp a

lemma lifts {A U : Type} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    {f : U → A} (h : Submodule.span ℂ (Set.range f) = ⊤)
    {k : ℕ} (e : finrank ℂ A = k) :
    ∃ z : Fin k → U, Submodule.span ℂ (Set.range (f ∘ z)) = ⊤ := by
  obtain ⟨s,hs,g,li⟩ := exists_linearIndependent ℂ (Set.range f)
  rw [h, ← Subtype.range_coe (s := s)] at g
  let b := Basis.mk li g.ge
  have := li.finite
  let := Fintype.ofFinite s
  let i := (Fintype.equivFinOfCardEq ((finrank_eq_card_basis b).symm.trans e)).symm
  choose z hz using fun j => hs (i j).property
  exact ⟨z, by rw [show f ∘ z = Subtype.val ∘ i from funext hz, i.surjective.range_comp, g]⟩

end

section
variable {A : Type} [CommRing A] [IsDomain A]

set_option maxHeartbeats 550000 in
lemma factors_through_localization {p : Ideal A} [p.IsPrime] {y : A →+* ℂ}
    (hy : Injective y) :
    ∃ τ : Localization.AtPrime p →+* ℂ, Injective τ ∧ τ.comp (algebraMap A _) = y := by
  have hp (r : p.primeCompl) : IsUnit (y r) :=
    isUnit_iff_ne_zero.mpr ((map_ne_zero_iff y hy).mpr (fun e => r.property (e.symm ▸ p.zero_mem)))
  refine ⟨IsLocalization.lift hp, (IsLocalization.lift_injective_iff hp).mpr (fun a b => ?_),
    RingHom.ext (fun _ => IsLocalization.lift_eq ..)⟩
  exact (IsLocalization.injective (Localization.AtPrime p) p.primeCompl_le_nonZeroDivisors).eq_iff.trans
    hy.eq_iff.symm


variable {M V W : Type} [AddCommGroup M] [Module A M] [Module.Finite A M]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

open Module

lemma local_flat (p : Ideal A) [p.IsPrime]
    {x y : A →+* ℂ} (hx : RingHom.ker x = p) (hy : Injective y)
    {f : M → V} {g : M → W} (bf : IsBC x f) (bg : IsBC y g)
    (rank : finrank ℂ V = finrank ℂ W) :
    Module.Flat A (LocalizedModule p.primeCompl M) := by
  obtain ⟨τ, ti, rfl⟩ := factors_through_localization (p := p) hy
  have := bf.finite
  obtain ⟨z, hz⟩ := lifts bf.span_range rank
  obtain ⟨r, hr, s⟩ := spans_after bf hz
  let R := Localization.AtPrime p
  have u : IsUnit (algebraMap A R r) :=
    IsLocalization.map_units R (⟨r, fun h => hr (hx.ge h)⟩ : p.primeCompl)
  have li : LinearIndependent ℂ (g ∘ z) := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, s.base bg (u.map τ),
      finrank_top, Fintype.card_fin]
  let v := LocalizedModule.mkLinearMap p.primeCompl M
  have bv := (LocalizedModule.isBaseChange p.primeCompl M).isBC
  obtain ⟨L, hL⟩ := bv.exists_liftₛₗ τ bg.linearMap
  have li' : LinearIndependent R (v ∘ z) := by
    refine Fintype.linearIndependent_iff.mpr fun a ha i => ti ?_
    rw [map_zero]
    refine Fintype.linearIndependent_iff.mp li (τ ∘ a) ?_ i
    have e := congrArg L ha
    simpa only [comp_apply, v, map_zero, map_sum, LinearMap.map_smulₛₗ, hL,
      IsBC.linearMap_apply] using e
  have := Module.Free.of_basis (Basis.mk li' (s.base bv u).ge)
  exact Module.Flat.trans A R _

end

theorem hall_flat {H : Hall} {M : Type} [AddCommGroup M] [Module H.A M] [Module.Finite H.A M]
    {V : H.Mark → Type} [∀ s, AddCommGroup (V s)] [∀ s, Module ℂ (V s)]
    {f : ∀ s, M → V s} (bc : ∀ s, IsBC (H.eval s) (f s))
    (rank : ∀ s t, finrank ℂ (V s) = finrank ℂ (V t)) :
    Module.Flat H.A M := by
  let : GeometricPeriods.Tin := GeometricPeriods.Tin.of_prerequisites
  apply Module.flat_of_localized_maximal
  intro p h
  have dt : ∃ x, p ≤ RingHom.ker (H.eval x) := by
    by_contra! h0
    have ht : Ideal.span (p : Set H.A) = ⊤ := Hall.eval_span fun s => Set.not_subset.mp (h0 s)
    exact h.ne_top ((Ideal.span_eq _).symm.trans ht)
  obtain ⟨x,hx⟩ := dt
  obtain ⟨y,hy⟩ := H.dense_loc_injective.nonempty
  have e : RingHom.ker (H.eval x) = p := (h.eq_of_le (RingHom.ker_ne_top _) hx).symm
  exact local_flat p e hy (bc x) (bc y) (rank x y)

end JSP1045.BettiFrame.LogModel
#print axioms JSP1045.BettiFrame.LogModel.hall_flat
