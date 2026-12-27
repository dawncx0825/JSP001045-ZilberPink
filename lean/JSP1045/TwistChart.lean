import JSP1045.TwistGroup
import OAI.AlgebraicGeometry.ZilberPink.AG.QTwist
import OAI.AlgebraicGeometry.ZilberPink.AG.FiberComponent

/-! Conjugating an affine parameter fibre and its map to the group. -/
noncomputable section
namespace JSP1045
open CategoryTheory AlgebraicGeometry Set
open OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.AG

variable {B : Type} [Var B] [QForm B] {F : Set B} [Fact (ZLC F)] (σ : QGal)

theorem conjugate_lift (cf : ZC F) [Fact (ZLC (qconj σ '' F))] :
    ∃ u : (model ↥(qconj σ '' F)).X ⟶ (model F).X,
      u ≫ (model F).π = (model ↥(qconj σ '' F)).π ≫ twistBase σ ∧
      ∀ (x : F), u (supp (⟨qconj σ x.val,mem_image_of_mem _ x.prop⟩ : ↥(qconj σ '' F))) =
        supp x := by
  let D := qconj σ '' F
  let i := (morph_val (s := F)).arrow
  let k := (morph_val (s := D)).arrow
  let l := k.hom ≫ (twistCart σ B).hom
  have hi : IsImmersion i.hom := imm_val.prop
  have hcl : IsClosed (range i.hom) := by
    rw [show i = (morph_val (s := F)).arrow from rfl, ← sch_range morph_val,Subtype.range_val]
    exact cf.sch_closed
  have sub : range l ⊆ range i.hom := by
    rw [← image_univ, image_subset_iff,← schClosure_univ (X := ↥D)]
    apply (schClosure_subset_iff (hcl.preimage l.continuous)).mpr
    rintro ⟨y,hy⟩ _
    obtain ⟨x,hx,rfl⟩ := hy
    refine ⟨supp (⟨x,hx⟩ : F),?_⟩
    unfold l i k
    rw [Scheme.Hom.comp_apply,Morph.hom_supp,Morph.hom_supp]
    exact (twistCart_supp σ x).symm
  obtain ⟨u,hu⟩ := PeriodRelations.Varieties.lift_of_range_subset l i.hom sub
  refine ⟨u,?_,?_⟩
  · rw [← i.over,← Category.assoc,hu]
    dsimp [l]
    rw [Category.assoc,SFT.Cart.over,← Category.assoc,k.over]
  · intro x
    apply i.hom.isEmbedding.injective
    rw [← Scheme.Hom.comp_apply,hu]
    unfold l i k
    rw [Scheme.Hom.comp_apply,Morph.hom_supp,Morph.hom_supp]
    exact twistCart_supp σ x.val


variable {G G' : AGp (Sp ℂ)} {d : G.SemiData} {d' : G'.SemiData}
  {j : B → Points d} {j' : B → Points d'}

theorem conjugate_morph (c : AGp.Cart (Sp.map σ.toAlgHom.toRingHom) G' G)
    (cf : ZC F) [Fact (ZLC (qconj σ '' F))] (m : Morph (F.domRestrict j))
    (e : ∀ x ∈ F, twistAdd d d' σ c (j x) = j' (qconj σ x)) :
    Morph ((qconj σ '' F).domRestrict j') := by
  obtain ⟨u,hu,su⟩ := conjugate_lift σ cf
  let D := qconj σ '' F
  let v := u ≫ m.arrow.hom
  have h : v ≫ G.alg.π = (model D).π ≫ Sp.map σ.toAlgHom.toRingHom := by
    unfold v
    rw [Category.assoc,show m.arrow.hom ≫ G.alg.π = (model F).π from m.arrow.over]
    exact hu
  let r : model D ⟶ model (Points d') :=
    ⟨c.alg.pb.lift v (model D).π h, c.alg.pb.lift_snd _ _ _⟩
  have rv : r.hom ≫ c.alg.hom = v := c.alg.pb.lift_fst _ _ _
  refine ⟨r,funext ?_⟩
  rintro ⟨y,x,hx,rfl⟩
  apply supp_injective
  apply (twistSupport d d' σ c).injective
  symm
  change c.alg.hom (supp (onPts r _)) = twistSupport d d' σ c (supp (j' (qconj σ x)))
  rw [← e x hx,twist_supp_add,← hom_supp,← Scheme.Hom.comp_apply,rv]
  unfold v
  rw [Scheme.Hom.comp_apply,su (⟨x,hx⟩ : F),m.hom_supp]
  rfl

end JSP1045

namespace JSP1045
open CategoryTheory AlgebraicGeometry Set
open OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.AG

variable {B : Type} [Var B] [QForm B] {F : Set B} [Fact (ZLC F)] (σ : QGal)
variable {G G' : AGp (Sp ℂ)} {d : G.SemiData} {d' : G'.SemiData}
  {j : B → Points d} {j' : B → Points d'}

theorem conjugate_finite_chart (c : AGp.Cart (Sp.map σ.toAlgHom.toRingHom) G' G)
    (cf : ZC F) [Fact (ZLC (qconj σ '' F))] (m : FiniteChart F j)
    (e : ∀ x ∈ F, twistAdd d d' σ c (j x) = j' (qconj σ x)) :
    FiniteChart (qconj σ '' F) j' := by
  refine ⟨conjugate_morph σ c cf m.morph e,?_⟩
  intro y
  obtain ⟨x,rfl⟩ := (twistAdd d d' σ c).surjective y
  apply ((m.fibres x).image (qconj σ)).subset
  rintro _ ⟨⟨z,hz,rfl⟩,h⟩
  exact ⟨z,⟨hz,(twistAdd d d' σ c).injective ((e z hz).trans h)⟩,rfl⟩

end JSP1045
