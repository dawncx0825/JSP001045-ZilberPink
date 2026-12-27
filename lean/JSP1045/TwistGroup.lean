import JSP1045.TransportCoset
import OAI.NumberTheory.Transcendence.MixedTate.AV.BaseChange

/-! Semilinear base change gives an additive Zariski homeomorphism
preserving dimensions of every subset. -/
noncomputable section
namespace JSP1045
open CategoryTheory AlgebraicGeometry Set
open OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.AG
attribute [local instance high] zar

variable {G G' : AGp (Sp ℂ)} (d : G.SemiData) (d' : G'.SemiData)
    (σ : QGal) (c : AGp.Cart (Sp.map σ.toAlgHom.toRingHom) G' G)

def twistAdd : Points d ≃+ Points d' :=
  let e : G.ratPt ≃+ G.pt (Sp.pt σ.toAlgHom.toRingHom) :=
    G.mapEquiv σ.toRingEquiv (by simp)
  let a : G'.ratPt ≃+ G.pt (Sp.pt σ.toAlgHom.toRingHom) :=
    c.pt (by rw [Sp.map_pt, Sp.toRingHom_pt, RingHom.id_comp])
  e.trans a.symm

theorem twistAdd_val (x : Points d) :
    c.alg.hom.pt (points (Points d') (twistAdd d d' σ c x)).val =
      (points (Points d) x).val.map σ.toAlgHom.toRingHom := by
  let e : G.ratPt ≃+ G.pt (Sp.pt σ.toAlgHom.toRingHom) :=
    G.mapEquiv σ.toRingEquiv (by simp)
  let a : G'.ratPt ≃+ G.pt (Sp.pt σ.toAlgHom.toRingHom) :=
    c.pt (by rw [Sp.map_pt, Sp.toRingHom_pt, RingHom.id_comp])
  exact congrArg Subtype.val (a.apply_symm_apply (e x))

private theorem twist_iso : IsIso (Sp.map σ.toAlgHom.toRingHom) := by
  refine ⟨Sp.map σ.symm.toAlgHom.toRingHom,?_,?_⟩ <;>
    rw [← Sp.map_comp,← Sp.map_id] <;> congr 1 <;> ext x <;> simp

def twistSupport : (model (Points d')).X ≃ₜ (model (Points d)).X := by
  letI := twist_iso σ
  let f := c.alg.hom
  change G'.alg.X ≃ₜ G.alg.X
  exact {
    toFun := f
    invFun := inv f
    left_inv := fun x => by rw [← Scheme.Hom.comp_apply,IsIso.hom_inv_id]; rfl
    right_inv := fun x => by rw [← Scheme.Hom.comp_apply,IsIso.inv_hom_id]; rfl
    continuous_toFun := f.continuous
    continuous_invFun := (inv f).continuous }

lemma twist_supp_add (x : Points d) :
    twistSupport d d' σ c (supp (twistAdd d d' σ c x)) = supp x := by
  change c.alg.hom (points (Points d') (twistAdd d d' σ c x)).val.support = _
  rw [← Scheme.pt.support_pt,twistAdd_val,Scheme.pt.support_map]
  rfl

def twistTransport : Transport d d' := by
  let a := twistAdd d d' σ c
  let e := twistSupport d d' σ c
  have h : supp ∘ a = e.symm ∘ supp :=
    funext fun x => e.eq_symm_apply.mpr (twist_supp_add d d' σ c x)
  have k : supp ∘ a.symm = e ∘ supp := by
    funext y
    obtain ⟨x,rfl⟩ := a.surjective y
    rw [Function.comp_apply,a.symm_apply_apply]
    exact (twist_supp_add d d' σ c x).symm
  have ca : Continuous a := supp_isEmbedding.continuous_iff.mpr (by
    rw [h]; exact e.symm.continuous.comp supp_isEmbedding.continuous)
  have cb : Continuous a.symm := supp_isEmbedding.continuous_iff.mpr (by
    rw [k]; exact e.continuous.comp supp_isEmbedding.continuous)
  refine ⟨⟨a.toEquiv,ca,cb⟩,a.map_add,fun W => ?_⟩
  have z : schClosure (a '' W) = e.symm '' schClosure W := by
    change closure (supp '' (a '' W)) = e.symm '' closure (supp '' W)
    rw [Homeomorph.image_closure,image_image,image_image]
    exact congrArg (fun g => closure (g '' W)) h
  change dimZ (a '' W) = _
  unfold dimZ
  rw [z,← (e.symm.image (schClosure W)).isHomeomorph.topologicalKrullDim_eq]

end JSP1045
