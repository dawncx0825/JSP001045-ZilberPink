import JSP1045.HallParameters
import JSP1045.MarkGroupClosed

/-! Use the field of definition of the ambient group as the parameter
space. The subscheme being tested already maps into Y, so its integer
input uses no additional equations. -/
noncomputable section
namespace JSP1045.HallTile
open AlgebraicGeometry CategoryTheory Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Groups
open PeriodBounds.MarkedSystems SFT
open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.AG
open BettiFrame.Family
variable {G : AGp (Sp ℂ)} {d : G.SemiData} {Y Z : Set (Points d)}
  {H J : Hall} {P : SNC J.A} {y : Option (Fin 1) → (SFT.base (Sp J.A) ⟶ P.U)}

def locus (f : Hom J H) : Set J.Pt := f.pt ⁻¹' {H.a}

lemma closed_locus (f : Hom J H) : ZC (locus f) :=
  zc_singleton.preimage (qmorph_hall_hom f).morph

lemma fixed_coeff {f : Hom J H} {σ : QGal}
    (h : (qconj σ '' locus f ∩ locus f).Nonempty) :
    ∀ z, σ (H.a z) = H.a z := by
  obtain ⟨_,⟨s,hs,rfl⟩,e⟩ := h
  have k : qconj σ H.a = H.a := by
    rw [← (show f.pt s = H.a from hs),(qmorph_hall_hom f).qconj_apply]
    exact (show f.pt (qconj σ s) = H.a from e).trans (show f.pt s = H.a from hs).symm
  intro z
  rw [← qconj_hall, k]

set_option maxHeartbeats 500000 in
theorem from_locus (f : Hom J H) (inj : Function.Injective H.a.toRingHom)
    (j : J.Pt → Points d)
    (m : letI : Fact (ZLC (locus f)) := ⟨(closed_locus f).zlc⟩; FiniteChart (locus f) j)
    (sub : ∀ s ∈ locus f, j s ∈ Y)
    (cov : ∀ r : J.A, r ≠ 0 → ∃ O, ZO O ∧ (Z ∩ O).Nonempty ∧
      Z ∩ O ⊆ j '' (locus f ∩ {z | z r ≠ 0}))
    (tag : ∀ σ : QGal, (∀ z, σ (H.a z) = H.a z) →
      ∃ e : Transport d d, e.e '' Y = Y ∧ ∀ z ∈ locus f, e.e (j z) = j (qconj σ z))
    (present : ∀ s ∈ locus f, PresentsAt d P y s (j s)) :
    Nonempty (Model d Y Z P y) := by
  classical
  obtain ⟨I,b,gen,finite⟩ := parameters inj
  obtain ⟨u,hu⟩ := Algebra.FiniteType.out (R := H.E) (A := H.A)
  let r : (FI.of u) → H.A := Subtype.val
  have g : Algebra.adjoin H.E (range r) = ⊤ := by rw [show range r = u from Subtype.range_val,hu]
  have e := (hall_coord_imm H r g).imm.injective
  refine ⟨⟨I,FI.of u,nil,f.ψ ∘ b,H.a ∘ b,f.ψ ∘ r,H.a ∘ r,Empty.elim,gen,?_,
    locus f,?_,?_,closed_locus f,j,m,cov,?_,fun σ h => tag σ (fixed_coeff h),present⟩⟩
  · apply (finite.image (fun s : H.Pt => fun k => s (r k))).subset
    rintro _ ⟨s,h,rfl⟩
    exact ⟨f.pt s,h,rfl⟩
  · intro s
    exact ⟨fun h => congrArg (fun t : H.Pt => fun k => t (r k)) (show f.pt s = H.a from h), fun h => @e (f.pt s) H.a h⟩
  · intro s h k
    exact congrArg (fun t : H.Pt => t (b k)) (show f.pt s = H.a from h)
  · intro s h
    exact ⟨fun _ k => k.elim,fun _ => sub s h⟩

end JSP1045.HallTile
