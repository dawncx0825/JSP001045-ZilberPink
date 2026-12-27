import JSP1045.PrymDivLinear

/-! Bertini for the full linear system, and the Morse condition
on the complement of the poles of a pencil. -/
noncomputable section
set_option maxHeartbeats 76000
namespace JSP1045.Prym.BranchSystem
open AlgebraicGeometry CategoryTheory Limits Scheme Filter Set
open OAI.NumberTheory.Transcendence LineBundle

variable {k : Type} [Field k] {X Y : SchFT k} {L : X.X.Line}
    {s h : X.X.Raw} (W : BranchSystem L s h X.π)

abbrev sectionAt (v : W.ι → k) := X.π.linCombo v W.w

lemma reg (v : W.ι → k) : (L^2).Reg (W.sectionAt v) :=
  X.π.reg_sum_spCoord W.gen.reg v

lemma separates (x : X.X) : X.π.JetSeparatesAt x W.w := by
  have := W.embedding
  exact ((W.basisGen.hasCoords.jetSeparatesAt X.π x).pow
    (by decide : 0 < 2)).of_subfamily W.quadratics

lemma avoids {E : Set X.X} (hE : E.Finite) :
    ∀ᶠ u in generalCoefficients W.ι k, ∀ x ∈ E, IsUnit (W.sectionAt u x) := by
  apply (eventually_all_finite hE).mpr
  intro x _
  simpa [sectionAt,Hom.linCombo] using X.π.eventually_isUnit_sum 0 (W.gen.exists_isUnit x)

lemma simple [Smooth X.π] :
    ∀ᶠ u in generalCoefficients W.ι k,
      ∃ I, SimpleSection X (L^2) (W.sectionAt u) I := by
  let D := fun i : Fin 0 => i.elim0 (α := X.X.IdealSheafData)
  have H : X.π.SNC D := Hom.snc_empty.mpr inferInstance
  filter_upwards [H.bertini (reg_zero _) W.gen.reg W.separates] with u hu
  obtain ⟨I,he,hi⟩ := hu
  exact ⟨I,W.reg u,by simpa only [zero_add,sectionAt,Hom.linCombo] using he,
    hi.restrict (e := fun _ : Unit => none) (Function.injective_of_subsingleton _)⟩

lemma renders_open (j : Y ⟶ X) [IsOpenImmersion j.hom] (u : Y.X.Rawˣ) :
    Y.Renders (fun i => j.hom.rawMap (W.w i) * u.val) := by
  classical
  let := Fintype.ofFinite W.η
  have := W.embedding
  have : Mono (prod.lift Y.π (j.hom ≫ W.basisGen.hom)) := by
    rw [← j.over,← prod.comp_lift]
    infer_instance
  refine (SFT.renders_quadratic (X := Y) (W.basisGen.hasCoords.comp j.hom)
    _ (Pi.isUnit_iff.mp u.isUnit)).of_subfamily fun a => ?_
  obtain ⟨i,hi⟩ := W.quadratics a
  exact ⟨i,by rw [hi,map_prod]⟩

lemma ratios [IsAlgClosed k] [Smooth Y.π]
    (j : Y ⟶ X) [IsOpenImmersion j.hom] (b : Y.X.Rawˣ)
    (hb : (j.hom.lineMap (L^2)).Reg b.val) (two : (2 : k) ≠ 0) :
    ∀ᶠ u in generalCoefficients W.ι k,
      Y.SimpleMorse (j.hom.rawMap (W.sectionAt u) * (b⁻¹).val) := by
  have hr (i : W.ι) : Y.X.RegOn univ (j.hom.rawMap (W.w i) * (b⁻¹).val) := by
    have h' : (1 : Y.X.Line).Reg (j.hom.rawMap (W.w i) * (b⁻¹).val) := by
      simpa only [mul_inv_cancel] using ((W.gen.reg i).pull j.hom).mul hb.inv
    exact fun x _ => (h' x).scheme
  filter_upwards [(W.renders_open j b⁻¹).generally_simple_morse hr two] with u hu
  rw [Hom.linCombo_mul] at hu
  rw [sectionAt,Hom.rawMap_linCombo' _ _ _ _ _ j.over]
  exact hu

end JSP1045.Prym.BranchSystem
#print axioms JSP1045.Prym.BranchSystem.simple
#print axioms JSP1045.Prym.BranchSystem.ratios
