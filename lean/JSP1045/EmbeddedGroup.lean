import JSP1045.ExpBound

/-! Recovering an algebraic group from a closed subgroup of complex points. -/
noncomputable section
namespace JSP1045
open CategoryTheory AlgebraicGeometry Set OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.AG

/-- A subvariety closed under the group law as a scheme. -/
structure Embedded (G : AGp (Sp ℂ)) where
  A : SchFT ℂ
  j : A ⟶ G.alg
  imm : IsImmersion j.hom
  zero : SFT.base (Sp ℂ) ⟶ A
  add : A.prod A ⟶ A
  neg : A ⟶ A
  zero_j : zero ≫ j = G.zeroHom
  add_j : add ≫ j = SFT.prodMap j j ≫ G.addHom
  neg_j : neg ≫ j = j ≫ G.negHom

namespace Embedded
variable {G : AGp (Sp ℂ)} (E : Embedded G)
variable {R R' : Type} [CommRing R] [CommRing R'] {s : (Sp ℂ).pt R} {s' : (Sp ℂ).pt R'}

def incl (x : E.A.pt s) : G.pt s := (G.rawEquiv _).symm (E.j.pt x)

theorem inj (s : (Sp ℂ).pt R) : Function.Injective (E.incl (s := s)) := by
  have := E.imm
  intro x y h
  apply Subtype.ext
  exact E.j.hom.pt_injective (congrArg Subtype.val ((G.rawEquiv _).symm.injective h))

theorem incl_transfer (φ : R →+* R') (h : s.map φ = s') (x : E.A.pt s) :
    E.incl (AGp.transferPt E.A φ h x) = G.map φ h (E.incl x) := by
  apply AGp.pt.ext
  exact Scheme.pt.pt_map _ _ _

def subgroup (s : (Sp ℂ).pt R) : AddSubgroup (G.pt s) where
  carrier := range (E.incl (s := s))
  zero_mem' := by
    refine ⟨E.zero.pt (SFT.basePt s), ?_⟩
    unfold incl
    rw [← SFT.pt_comp, E.zero_j, AGp.zeroHom_pt, Equiv.symm_apply_apply]
  add_mem' := by
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    refine ⟨E.add.pt (SFT.pairPt x y), ?_⟩
    unfold incl
    rw [← SFT.pt_comp, E.add_j, SFT.pt_comp, SFT.prodMap_pt, SFT.fst_pairPt,
      SFT.snd_pairPt, AGp.addHom_pair, Equiv.symm_apply_apply]
  neg_mem' := by
    rintro _ ⟨x,rfl⟩
    refine ⟨E.neg.pt x, ?_⟩
    unfold incl
    rw [← SFT.pt_comp, E.neg_j, SFT.pt_comp, AGp.negHom_pt, Equiv.symm_apply_apply]

def equiv (s : (Sp ℂ).pt R) : E.A.pt s ≃ E.subgroup s :=
  Equiv.ofInjective E.incl (E.inj s)

theorem incl_add (x y : E.A.pt s) :
    letI := (E.equiv s).addCommGroup
    E.incl (x + y) = E.incl x + E.incl y := by
  let _ := (E.equiv s).addCommGroup
  change ((E.equiv s (x + y)) : G.pt s) = _
  rw [Equiv.add_def, Equiv.apply_symm_apply]
  rfl

def group : AGp (Sp ℂ) where
  alg := E.A
  grp s := (E.equiv s).addCommGroup
  naturality φ h x y := by
    apply E.inj
    rw [E.incl_transfer, E.incl_add, map_add, E.incl_add, E.incl_transfer, E.incl_transfer]

def hom : E.group ⟶ G :=
  AGp.ofAlg _ _ E.j (by
    intro R _ s x y
    exact E.incl_add (E.group.rawEquiv s x) (E.group.rawEquiv s y))

theorem hom_pt (x : E.group.pt s) : E.hom.pt s x = E.incl (E.group.rawEquiv s x) := rfl

theorem hom_injective (s : (Sp ℂ).pt R) : Function.Injective (E.hom.pt s) :=
  (E.inj s).comp (E.group.rawEquiv s).injective

variable (d : G.SemiData) (H : AddSubgroup (Points d))

theorem realize (hc : ZC (H : Set (Points d))) :
    ∃ F : Embedded G, range (fun x : F.group.ratPt => (F.hom.pt (Sp.pt (.id ℂ)) x : Points d)) =
      (H : Set (Points d)) := by
  let S : Set (Points d) := H
  have : Fact (ZLC S) := ⟨hc.zlc⟩
  let j : model S ⟶ G.alg := (morph_val (s := S)).arrow
  let a : S × S → S := fun p => ⟨p.1.val + p.2.val,H.add_mem p.1.property p.2.property⟩
  let n : S → S := fun p => ⟨-p.val,H.neg_mem p.property⟩
  have ma : Morph a := morph_subtype_iff.mpr ((add_morph d).comp
    ((morph_val (s := S)).prodMap (morph_val (s := S))))
  have mn : Morph n := morph_subtype_iff.mpr ((neg_morph d).comp (morph_val (s := S)))
  let z : S := ⟨0,H.zero_mem⟩
  let i := (model S).sectionEquiv (points S z)
  have jp (x : S) : j.pt (points S x) = G.rawEquiv _ x.val :=
    (morph_val (s := S)).arrow_points x
  have zj : i ≫ j = G.zeroHom := by
    apply SFT.Hom.ext_ratPt
    intro x
    rw [SFT.pt_comp, AGp.zeroHom_pt]
    unfold i
    rw [SFT.pt_sectionEquiv, jp]; rfl
  have aj : ma.arrow ≫ j = SFT.prodMap j j ≫ G.addHom := by
    apply SFT.Hom.ext_ratPt
    intro x
    obtain ⟨⟨v,w⟩,rfl⟩ := (points (S × S)).surjective x
    rw [SFT.pt_comp, ma.arrow_points, jp, SFT.pt_comp, SFT.prodMap_pt, points_prod,
      SFT.fst_pairPt, SFT.snd_pairPt, jp, jp, AGp.addHom_pair]
    rfl
  have nj : mn.arrow ≫ j = j ≫ G.negHom := by
    apply SFT.Hom.ext_ratPt
    intro x
    obtain ⟨v,rfl⟩ := (points S).surjective x
    rw [SFT.pt_comp, mn.arrow_points, jp, SFT.pt_comp, jp, AGp.negHom_pt]; rfl
  let F : Embedded G := ⟨model S,j,(imm_val (s := S)).prop,i,ma.arrow,mn.arrow,zj,aj,nj⟩
  refine ⟨F,?_⟩
  have inclp (x : S) : F.incl (points S x) = (x.val : G.ratPt) :=
    (G.rawEquiv _).symm_apply_eq.mpr (jp x)
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨v,hv⟩ := (points S).surjective (F.group.rawEquiv _ x)
    have eq : (F.hom.pt (Sp.pt (.id ℂ)) x : Points d) = v.val :=
      (congrArg (fun y : F.A.ratPt => F.incl y) hv.symm).trans (inclp v)
    exact (congrArg (fun a : Points d => a ∈ S) eq).mpr v.property
  · exact fun hy => ⟨(F.group.rawEquiv _).symm (points S ⟨y,hy⟩),inclp ⟨y,hy⟩⟩

end Embedded
end JSP1045
