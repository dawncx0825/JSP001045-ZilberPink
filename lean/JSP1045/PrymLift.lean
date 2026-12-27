import Mathlib.Analysis.Complex.Polynomial.Basic
import OAI.NumberTheory.Transcendence.Geo.Point.ACRange
import OAI.NumberTheory.Transcendence.Geo.Point.Residue
import Mathlib.RingTheory.Spectrum.Prime.Chevalley

/-! Extension of complex specializations on a dense open with one
prescribed nonvanishing condition on the extension. -/
noncomputable section
namespace JSP1045.Prym
open AlgebraicGeometry CategoryTheory Topology Filter Function Set PrimeSpectrum

lemma generic_stable {X : Type} [TopologicalSpace X] {p : X} (gen : ∀ q, p ⤳ q)
    {s : Set X} (hs : IsConstructible s) : ∀ᶠ q in 𝓝 p, q ∈ s ↔ p ∈ s := by
  induction hs using IsConstructible.empty_union_induction with
  | open_retrocompact U ho _ =>
    by_cases h : p ∈ U
    · filter_upwards [ho.mem_nhds h] with _ e using iff_of_true e h
    · exact Eventually.of_forall fun q => iff_of_false
        (fun e => h ((gen q).mem_open ho e)) h
  | union s _ t _ a b =>
    filter_upwards [a,b] with _ i j using or_congr i j
  | compl s _ a => filter_upwards [a] with _ i using not_congr i

theorem dense_lift {R A : Type} [CommRing R] [IsDomain R] [CommRing A] [IsDomain A]
    {f : R →+* A} (inj : Injective f) (fp : f.FinitePresentation) (a : A) (na : a ≠ 0) :
    ∃ b : R, b ≠ 0 ∧ ∀ s : R →+* ℂ, s b ≠ 0 →
      ∃ t : A →+* ℂ, t.comp f = s ∧ t a ≠ 0 := by
  let p : PrimeSpectrum A := ⟨⊥,inferInstance⟩
  let q := PrimeSpectrum.comap f p
  have eq : q.asIdeal = ⊥ := (RingHom.injective_iff_ker_eq_bot f).mp inj
  have gen (x : PrimeSpectrum R) : q ⤳ x :=
    (PrimeSpectrum.le_iff_specializes _ _).mp (show q.asIdeal ≤ x.asIdeal by rw [eq]; exact bot_le)
  have h := generic_stable gen (isConstructible_comap_image fp (isConstructible_basicOpen (f := a)))
  have hu : q ∈ PrimeSpectrum.comap f '' (basicOpen a : Set (PrimeSpectrum A)) := ⟨p,na,rfl⟩
  obtain ⟨_,⟨b,rfl⟩,hb,sub⟩ := isTopologicalBasis_basic_opens.mem_nhds_iff.mp
    (h.mono (fun _ i => i.mpr hu) : PrimeSpectrum.comap f '' (basicOpen a : Set (PrimeSpectrum A)) ∈ 𝓝 q)
  change q ∈ basicOpen b at hb
  rw [mem_basicOpen,eq] at hb
  refine ⟨b,hb,?_⟩
  intro s hs
  have hsb : (Sp.pt s).support ∈ basicOpen b := by
    change b ∉ (Sp.pt s).support.asIdeal
    rw [Sp.support_asIdeal_field,Sp.toRingHom_pt]
    exact hs
  obtain ⟨y,hy,hyq⟩ := sub hsb
  let V : (Sp A).Opens := basicOpen a
  let g := V.ι ≫ Sp.map f
  have : LocallyOfFiniteType (Sp.map f) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr (by
      let := f.toAlgebra
      have : Algebra.FinitePresentation R A := fp
      exact inferInstanceAs (Algebra.FiniteType R A))
  have : LocallyOfFiniteType g := by unfold g; infer_instance
  obtain ⟨z,hz⟩ := (g.ac_mem_range (Sp.pt s)).mpr ⟨⟨y,hy⟩,hyq⟩
  let w := V.ι.pt z
  refine ⟨w.toRingHom,?_,?_⟩
  · have u : (Sp.map f).pt w = Sp.pt s := hz
    simpa [Sp.map_pt] using congrArg Scheme.pt.toRingHom u
  · have hh : w.support ∈ basicOpen a := z.support.property
    change a ∉ w.support.asIdeal at hh
    rw [Sp.support_asIdeal_field] at hh
    exact hh

end JSP1045.Prym
#print axioms JSP1045.Prym.dense_lift
