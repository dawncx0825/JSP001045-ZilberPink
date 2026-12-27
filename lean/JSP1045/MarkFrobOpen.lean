import JSP1045.MarkFrobZero
import JSP1045.MarkFrobChart

/-! A test on an unmarked open family, common to all choices of
sections. The shift by q accounts for the boundary contribution. -/
noncomputable section
namespace JSP1045.FrobWeight

open AlgebraicGeometry CategoryTheory Matrix Module
open OAI.NumberTheory.Transcendence Cell PeriodBounds GeometricFamilies MarkedSystems
  PeriodRelations.EffectivePlaces Arith.Local
open JSP1045.BettiFrame.Family

variable {H : Hall} {P : SNC H.A}

def OpenTest (P : SNC H.A) : Prop :=
  ∀ (s : H.Mark) (E : IntermediateField ℚ ℂ), FiniteDimensional ℚ E →
    ∀ h : ∀ x, H.loc s x ∈ E, ∃ (σ : ℂ ≃ₐ[E] ℂ) (q : ℕ),
    let a := H.via (x := H.loc s) (y := H.loc s) σ.toAlgHom.toRingHom
      (fun x => σ.commutes ⟨_, h x⟩)
    1 < q ∧ ‖stdEmbInt 2 (H.chi 2 a).val‖ ^ 2 = (q:ℝ) ^ (-2 : ℤ) ∧
    ∃ (m r : ℕ)
      (c : Marking H (Fin m) (single P.U) 1) (d : Marking H (Fin r) (single P.bar) 1)
      (U : ArithmeticSystem 2 H (Fin m)) (B : ArithmeticSystem 2 H (Fin r))
      (u : Matrix (Fin m) (Fin r) ℚ),
      c.DefinesArithmeticTransport U ∧ d.DefinesArithmeticTransport B ∧
      Expresses u (pullB (H.seat (H.loc s)) ℚ 1 (singleMap P.j) ∘ d.b s) (c.b s) ∧
      PurePoly q 1 (B.tr s s a).val.charpoly ∧
      ∃ A : Matrix (Fin r) (Fin m) ℚ_[2], u.map (algebraMap ℚ ℚ_[2]) * A =
        (U.tr s s a).val - (q:ℚ_[2]) • (1 : Matrix (Fin m) (Fin m) ℚ_[2])

theorem OpenTest.absolute (test : OpenTest P) (I : Type) [Finite I] :
    AbsoluteTest P (SFT.markObj (Sp H.A) I) := by
  let := MarkArtin.laws
  have : IsProjective (SFT.markObj (Sp H.A) I).π := marks_projective I
  have stiff := BettiMarkingLaws.solid
    (Compatible.single (SnPair.compact (SFT.markObj (Sp H.A) I)))
  obtain ⟨k,e,_⟩ := BettiMarkingLaws.lattice H stiff 0
  obtain ⟨T,he,_⟩ := BettiMarkingLaws.rod 2 stiff e
  intro s E fd h
  obtain ⟨σ,q,hq,χ,m,r,c,d,U,B,u,hc,hd,hu,pur,bdy⟩ := test s E fd h
  exact ⟨σ,q,hq,χ,m,r,k,c,d,e,U,B,T,u,hc,hd,he,hu,pur,bdy,
    marks_fixed I he s (H.carrier σ.toAlgHom.toRingHom (fun x => σ.commutes ⟨_,h x⟩))⟩

end JSP1045.FrobWeight
#print axioms JSP1045.FrobWeight.OpenTest.absolute
