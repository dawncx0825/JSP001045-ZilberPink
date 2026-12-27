import JSP1045.PrymGeometric
import OAI.NumberTheory.Transcendence.Geo.Deligne.Density
import OAI.NumberTheory.Transcendence.MixedTate.Nori.MarkBetti

/-! Separation of marked sections on the anchored fiber under
arbitrary pointed changes of the base. -/
noncomputable section
namespace JSP1045.Prym
open AlgebraicGeometry CategoryTheory Function SFT
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems

variable {I : Type} [Finite I] {K B : Hall}
    {X : SFT (Sp K.A)} {Z : SFT (Sp B.A)} {g : Pass B K}

lemma separate {z : I → (base (Sp K.A) ⟶ X)} {w : I → (base (Sp B.A) ⟶ Z)}
    (a : Cart (Sp.map g.ψ) Z X) (pg : g.Pointed)
    (marks : ∀ i, (Cart.base _).Comm a (w i) (z i))
    (inj : Injective K.a.toRingHom) (iz : Injective z) :
    Injective ((markMap w).an (B.seat B.a)) := by
  let t := B.seat B.a
  intro x y e
  obtain ⟨i,rfl⟩ := (markPt t I).surjective x
  obtain ⟨j,rfl⟩ := (markPt t I).surjective y
  change (markMap w).pt (markPt t I i) = (markMap w).pt (markPt t I j) at e
  rw [markMap_pt,markMap_pt] at e
  have eq := congrArg (fun q => q.val.hom) (congrArg a.pt e)
  rw [(marks i).pt,(marks j).pt] at eq
  have em : Sp.map B.a.toRingHom ≫ Sp.map g.ψ = Sp.map K.a.toRingHom := by
    rw [← Sp.map_comp]
    exact congrArg (fun q : K.Pt => Sp.map q.toRingHom) pg.anchored
  change (Sp.map B.a.toRingHom ≫ Sp.map g.ψ) ≫ (z i).hom =
    (Sp.map B.a.toRingHom ≫ Sp.map g.ψ) ≫ (z j).hom at eq
  rw [em] at eq
  have := Deligne.dominant_sp_map _ inj
  have hij : i = j := by
    apply iz
    apply SFT.Hom.ext'
    exact ext_of_isDominant_of_isSeparated X.π ((z i).over.trans (z j).over.symm) _ eq
  rw [hij]

lemma two_raw (Y : Scheme.{0}) (p : Y ⟶ Sp K.A) : IsUnit (2 : Y.Raw) := by
  let f : K.E →+* Y.Raw := p.spCoord.comp (algebraMap K.E K.A)
  simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (two_ne_zero : (2 : K.E) ≠ 0)).map f

lemma compact_dim (Q : SNC K.A) (h : ∀ x, Q.U.π.rdim x = 1) (x : Q.bar.X) :
    Q.bar.π.rdim x = 1 := by
  obtain ⟨y,hy⟩ := Q.j.hom.denseRange.exists_mem_open
    (Q.bar.π.isLocallyConstant_rdim {Q.bar.π.rdim x}) ⟨x,rfl⟩
  have he := h y
  rw [← Q.j.over,Scheme.Hom.rdim_comp,Scheme.Hom.rdim_of_etale,zero_add] at he
  exact (show Q.bar.π.rdim (Q.j.hom y) = Q.bar.π.rdim x from hy).symm.trans he

end JSP1045.Prym
#print axioms JSP1045.Prym.separate
