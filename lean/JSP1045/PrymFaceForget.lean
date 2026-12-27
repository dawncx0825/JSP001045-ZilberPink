import JSP1045.PrymActualRead
import JSP1045.PrymFaceGeneric
import JSP1045.MarkSpecialization

/-! Forget the auxiliary nodes at the generic divisor, returning to the
original curve and the original sections via the Cartesian square. -/
noncomputable section
set_option maxHeartbeats 270000
namespace JSP1045.Prym.MarkedSmoothing
open AlgebraicGeometry CategoryTheory Scheme SFT
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems Cell
open Function Central WholeCover BettiFrame

variable {K : Hall} {X : SNC K.A} {I : Type} [Finite I] {z : I → (base (Sp K.A) ⟶ X.U)}
    {N : ℕ} (Z : MarkedSmoothing X z N)
    {b : (Sp (MvPolynomial Z.C.ι Z.J.E)).pt ℂ}
    {y : Z.C.forget.An b}

abbrev original (y : Z.C.forget.An b) :=
  (X.U.markCell z).HB ((Sp.map Z.g.ψ).pt (Z.pointAt y)) ℚ 1

theorem face_forget (inj : Injective K.a.toRingHom) (iz : Injective z)
    (dim : ∀ x, X.U.π.rdim x = 1) (E : Z.Split)
    (ker : ∀ x, y.val.toRingHom x = 0 ↔ Z.C.t ∣ x) :
    ∃ f : Z.rel E y →ₗ[ℚ] Z.original y, Surjective f := by
  have := Z.discrete_nodes dim E (Z.pointAt y)
  have hs (i : I) : (Z.w i).hom.rawMap Z.openSection = 0 := by
    have e := Z.exact_marks i
    change ((Z.w i).hom ≫ Z.Z.j.hom).rawMap Z.m.s = 0 at e
    rw [Scheme.Hom.comp_rawMap] at e
    exact e
  obtain ⟨u,w,_,_,_,sur⟩ := subquotient (X := Z.Z.U) E Z.reg Z.w (Z.pointAt y) hs
    (two_raw (K := Z.B) _ (𝟙 _)) (Z.face_separate inj iz ker)
  obtain ⟨m,hm⟩ := markMap_square_cart _ Z.a.U Z.marks
  let a := (Along.isCart_pairCart hm).pullBEquiv ℚ 1
    (show (Sp.map Z.g.ψ).pt (Z.pointAt y) = _ from rfl)
  exact ⟨a.symm.toLinearMap.comp (pullB _ ℚ 1 (pairMap _ _ _ _ w)),a.symm.surjective.comp sur⟩

end JSP1045.Prym.MarkedSmoothing
#print axioms JSP1045.Prym.MarkedSmoothing.face_forget
