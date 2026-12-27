module
public import JSP1045.PrymSource
public import JSP1045.PrymHall
public import OAI.NumberTheory.Transcendence.Geo.Deligne.BaseChange
public import OAI.NumberTheory.Transcendence.Geo.Proj.BaseChange

@[expose] public noncomputable section
namespace JSP1045.Prym

open OAI.NumberTheory.Transcendence
open AlgebraicGeometry CategoryTheory Module Cell Geo Function Matrix
open PeriodBounds.GeometricFamilies PeriodBounds.MarkedSystems IteratedPeriods

structure FamilyRules : Prop where
  test {K : Hall} {X : Cell (SchFT K.A)} (h : Compatible X) (i : ℤ) :
    Module.Finite K.A (X.HN i) ∧ Projective K.A (X.HN i) ∧
    ∀ t : K.A →+* ℂ, IsBC t (X.periodN t i)
  bc {H K : Hall} {X : Cell (SchFT K.A)} {Y : Cell (SchFT H.A)}
    {d : K.A →+* H.A} {f : Along Y X (Sp.map d)}
    (a : f.IsCart) (h : Compatible X) (i : ℤ) : IsBC d (f.pullN i)
  panel {H : Hall} {n : Type} [Fintype n] [DecidableEq n]
    (D : SchFT H.A) [Smooth D.π] [IsProjective D.π]
    (m : Marking H n (single D) 1)
    (d : Basis n H.A ((single D).HN 1)) :
    ∃ Q : Panel 2 H n, m.DefinesPeriodFrame d Q ∧ ((∃ ω, Q.Fits ω) → Q.Sound)

variable {ι : Type} [Finite ι] {B : RationalPrincipalOpen ι}

set_option maxHeartbeats 500000 in
theorem FamilyRules.source (r : FamilyRules) (X : CohomologyFamily B) (hi : X.d = 1)
    (A : SchFT B.R) [Smooth A.π] [IsProjective A.π] (he : X.cell = single A) :
    FamilySource X := by
  have comp : Compatible X.cell := by
    rw [he]
    exact Compatible.single (SnPair.compact A)
  obtain ⟨fin,proj,bc⟩ := r.test (K := rationalHall B) comp X.d
  refine ⟨⟨fin,proj,fun x => bc (B.evaluate x)⟩,fun {H} d => ?_⟩
  let a := Sp.map d
  let D := A.baseChange a
  have : IsProjective D.π :=
    IsProjective.of_isPullback (A.cart a).pb inferInstance
  have : Smooth D.π :=
    MorphismProperty.of_isPullback (A.cart a).pb (inferInstanceAs (Smooth A.π))
  have h : ∃ f : Along (single D) X.cell a, f.IsCart := by
    rw [he]
    exact ⟨_, Along.isCart_singleCart (A.cart a)⟩
  obtain ⟨f,hf⟩ := h
  have hb := r.bc (K := rationalHall B) (H := H) hf comp X.d
  exact ⟨_, f, hf, fun e => prepared_family (H := H) X hi hb e
    (Compatible.single (SnPair.compact D)) (r.panel D)⟩

end JSP1045.Prym
#print axioms JSP1045.Prym.FamilyRules.source
