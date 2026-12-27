import JSP1045.PrymFace
import OAI.NumberTheory.Transcendence.Geo.Smooth.SNCBasic
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.FilteredComparison

/-! Pull back a free smoothing base from an arbitrary Hall and localize
away from a closed bad locus disjoint from the full central fiber. -/
noncomputable section
namespace JSP1045.Prym
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open OAI.AlgebraicGeometry.ZilberPink AG Jacobi Transport

theorem isolate {A : Type} [CommRing A] (t : A) (Z : Set (PrimeSpectrum A))
    (closed : IsClosed Z) (off : ∀ p ∈ Z, t ∉ p.asIdeal) :
    ∃ b : A, ∀ p ∈ Z, 1 - t * b ∈ p.asIdeal := by
  obtain ⟨I,rfl⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).mp closed
  have top : I ⊔ Ideal.span {t} = ⊤ := by
    by_contra hn
    obtain ⟨m,hm,le⟩ := Ideal.exists_le_maximal _ hn
    exact off ⟨m,hm.isPrime⟩ ((PrimeSpectrum.mem_zeroLocus _ _).mpr (show I ≤ m from le_sup_left.trans le))
      ((show Ideal.span {t} ≤ m from le_sup_right.trans le) (Ideal.subset_span (Set.mem_singleton t)))
  have one : (1 : A) ∈ I ⊔ Ideal.span {t} := top.symm ▸ Submodule.mem_top
  obtain ⟨a,ha,b,hb,e⟩ := Submodule.mem_sup.mp one
  obtain ⟨v,rfl⟩ := Ideal.mem_span_singleton.mp hb
  refine ⟨v, fun p hp => (PrimeSpectrum.mem_zeroLocus _ _).mp hp ?_⟩
  rw [← e,add_sub_cancel_right]
  exact ha

abbrev hallChart (H : Hall) : AffineChart H.E where
  A := H.A
  geometric := H.geometric
  a := H.a

theorem free_at (H : Hall) (α : Type) [Finite α] :
    ∃ (J : Hall) (e : Pass J H), e.Principal ∧ e.lift J.zero = H.zero ∧
      Nonempty (FreeBase (hallChart J) α) := by
  let := GeometricPeriods.Tin.of_prerequisites
  obtain ⟨J,u,l,pu,ι,fi,t,et⟩ := oriel_etched H.zero
  have h : Charted J.E t :=
    ((etched_iff t).mp et).etale (RingHom.finitePresentation_algebraMap.mpr inferInstance)
  exact ⟨J,u,pu,l,freeBase α (S := hallChart J) h⟩

theorem FreeBase.shrink {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {S : AffineChart E} {α : Type} [Finite α] (B : FreeBase S α)
    (Z : Set (PrimeSpectrum B.Y.A)) (cl : IsClosed Z) (off : ∀ p ∈ Z, B.t ∉ p.asIdeal) :
    ∃ (C : FreeBase S α) (l : Hom C.Y.H B.Y.H), C.x = B.x.comp l ∧
      C.t = l.ψ B.t ∧ C.k = l.ψ ∘ B.k ∧
      (∀ c h i, C.branch c h i = l.ψ (B.branch c h i)) ∧
      (∀ p : PrimeSpectrum C.Y.A, PrimeSpectrum.comap l.ψ p ∉ Z) := by
  obtain ⟨b,hb⟩ := isolate B.t Z cl off
  obtain ⟨C,l,hl,cx,ct,ck⟩ := B.restrict (1 - B.t*b) (by
    intro j hj
    simp [hj])
  refine ⟨C,l,cx,ct,ck,?_,?_⟩
  · intro c h i
    simp only [branch,cx,ct,ck,Function.comp_apply,map_sub,map_mul,map_pow]
    rfl
  · intro p hp
    let := l.ψ.toAlgebra
    have := hl.away
    have u : IsUnit (l.ψ (1 - B.t*b)) := IsLocalization.Away.algebraMap_isUnit _
    exact p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ (hb _ hp) u)

end JSP1045.Prym
#print axioms JSP1045.Prym.free_at
#print axioms JSP1045.Prym.FreeBase.shrink
