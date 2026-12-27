import JSP1045.PrymSeparate
import JSP1045.PrymDiscrete
import JSP1045.PrymNodeBetti

/-! A geometric subquotient for the actual marked curve at its anchor.
The entire intersection cell and the forgetful morphism are defined
over the coefficient base. -/
noncomputable section
namespace JSP1045.Prym.MarkedSmoothing
open AlgebraicGeometry CategoryTheory Function SFT Set
open OAI.NumberTheory.Transcendence Cell PeriodBounds.MarkedSystems
open Central

variable {K : Hall} {X : SNC K.A} {I : Type}
    {z : I → (base (Sp K.A) ⟶ X.U)} {N : ℕ} (F : MarkedSmoothing X z N)

abbrev openLine := F.Z.j.hom.lineMap F.m.L
abbrev openSection := F.Z.j.hom.rawMap F.m.s
abbrev Split := DoubleCover F.openLine (F.openSection^2)
abbrev anchor := F.B.seat F.B.a

lemma reg : F.openLine.Reg F.openSection := F.m.transverse.sr.pull _
lemma split_exists : Nonempty F.Split := by
  obtain ⟨Y,p,y,hp,h⟩ := Quad.representable (F.W.basisGen.pull F.Z.j.hom) (F.reg.pow 2)
  exact ⟨⟨Y,p,y,h⟩⟩

lemma discrete_nodes (dim : ∀ x, X.U.π.rdim x = 1) (D : F.Split) (t : (Sp F.B.A).pt ℂ) :
    DiscreteTopology ((nodes (X := F.Z.U) D F.reg).pt t) := by
  have hd : ∀ x, F.Z.bar.π.rdim x = 1 := compact_dim F.Z fun x =>
    (Scheme.Hom.rdim_baseChange F.a.U.pb x).trans (dim _)
  have := (excision D F.reg).closed
  have : IsClosedImmersion (node D F.reg) :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) (square D F.reg) inferInstance
  have two := two_raw (K := F.B) _ (node D F.reg ≫ F.Z.U.π)
  have eq := (agree D (node D F.reg) F.reg two).mp (square D F.reg).w
  have e : (node D F.reg ≫ F.Z.j.hom).rawMap F.m.s = 0 := by
    rw [Scheme.Hom.comp_rawMap]; exact eq
  have h := F.m.transverse.discrete hd _ e t
  rw [Category.assoc,F.Z.j.over] at h
  exact h

theorem central_fiber [Finite I] (inj : Injective K.a.toRingHom) (iz : Injective z)
    (dim : ∀ x, X.U.π.rdim x = 1) (D : F.Split) :
    ∃ (u : markObj (Sp F.B.A) I ⟶ nodes (X := F.Z.U) D F.reg)
      (w : u ≫ glue D F.reg = markMap F.w ≫ 𝟙 F.Z.U)
      (j : (Cell.pair (glue (X := F.Z.U) D F.reg)).HB F.anchor ℚ 1 →+
        Betti.cohom ℚ ((total (X := F.Z.U) D F.reg).pt F.anchor) 1),
      Injective j ∧ range j = {x | (Betti.pull ℚ ((switch (X := F.Z.U) D F.reg).an F.anchor)).H 1 x = -x} ∧
      Surjective (pullB F.anchor ℚ 1 (pairMap _ _ _ _ w)) := by
  have := F.discrete_nodes dim D F.anchor
  apply subquotient D F.reg F.w F.anchor _ (two_raw (K := F.B) _ (𝟙 _))
    (separate F.a.U F.pg F.marks inj iz)
  intro i
  have e := F.exact_marks i
  change ((F.w i).hom ≫ F.Z.j.hom).rawMap F.m.s = 0 at e
  rw [Scheme.Hom.comp_rawMap] at e
  exact e

end JSP1045.Prym.MarkedSmoothing
#print axioms JSP1045.Prym.MarkedSmoothing.split_exists
#print axioms JSP1045.Prym.MarkedSmoothing.central_fiber
