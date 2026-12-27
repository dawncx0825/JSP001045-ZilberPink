import JSP1045.HallVerified

/-! Finite coverings on points and passage to a principal open. -/
noncomputable section
namespace JSP1045.HallTile
open AlgebraicGeometry Set OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.AG
open PeriodBounds.MarkedSystems
variable {H J K : Hall} {u : Pass K H} {f : Pass J K} {r : H.A}

theorem injective_inlet (h : u.Inlet r) : Function.Injective u.toHom.pt := by
  intro a b e
  let := u.ψ.toAlgebra
  have := h.away
  have eq : a.toRingHom = b.toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers r)
    exact congrArg Sol.toRingHom e
  exact Sol.ext fun x => DFunLike.congr_fun eq x

theorem finite_pt (h : f.ψ.Finite) (s : K.Pt) :
    (f.toHom.pt ⁻¹' {s}).Finite := by
  let := f.ψ.toAlgebra
  let := s.toRingHom.toAlgebra
  have : Module.Finite K.A J.A := h
  let embed : ↥(f.toHom.pt ⁻¹' {s}) → (J.A →ₐ[K.A] ℂ) := fun x =>
    { x.val.toRingHom with
      commutes' := fun a => congrArg (fun y : K.Pt => y a) (show f.toHom.pt x.val = s from x.prop) }
  apply finite_coe_iff.mp
  apply Finite.of_injective embed
  intro x y e
  exact Subtype.ext (Sol.ext fun a => DFunLike.congr_fun e a)

theorem surj_pt (h : Function.Surjective f.lift) : Function.Surjective f.toHom.pt := by
  intro s
  obtain ⟨t,rfl⟩ := K.surjective s
  obtain ⟨b,rfl⟩ := h t
  exact ⟨_,(f.loc_lift b).symm⟩

theorem pull_finite (hu : u.Inlet r) (hf : f.ψ.Finite) {S : Set H.Pt} (hs : S.Finite) :
    ((u.comp f).toHom.pt ⁻¹' S).Finite := by
  have e := hs.preimage (injective_inlet hu).injOn
  apply (e.biUnion fun s _ => finite_pt hf s).subset
  exact fun y hy => mem_biUnion hy (show y ∈ f.toHom.pt ⁻¹' {f.toHom.pt y} from rfl)

variable {B : Type} [Var B] {S : Set H.Pt} {j : H.Pt → B}
    [Fact (ZLC S)] [Fact (ZLC ((u.comp f).toHom.pt ⁻¹' S))]

lemma pull_chart (hu : u.Inlet r) (hf : f.ψ.Finite) (hj : FiniteChart S j) :
    FiniteChart ((u.comp f).toHom.pt ⁻¹' S) (j ∘ (u.comp f).toHom.pt) := by
  let a : ↥((u.comp f).toHom.pt ⁻¹' S) → S := fun z => ⟨_,z.prop⟩
  have m : Morph a := imm_val.morph_of_comp ((qmorph_hall_hom _).morph.comp morph_val)
  exact ⟨hj.morph.comp m,fun b => pull_finite hu hf (hj.fibres b)⟩

lemma pull_range (hu : u.Inlet r) (hf : Function.Surjective f.lift) :
    (j ∘ (u.comp f).toHom.pt) '' ((u.comp f).toHom.pt ⁻¹' S) =
      j '' (S ∩ {z | z r ≠ 0}) := by
  rw [image_comp,image_preimage_eq_inter_range,← hu.range_pt]
  change j '' (S ∩ range (u.toHom.pt ∘ f.toHom.pt)) = _
  rw [range_comp,(surj_pt hf).range_eq,image_univ]

end JSP1045.HallTile
