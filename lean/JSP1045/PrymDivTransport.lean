import JSP1045.PrymDivSystem

/-! Comparing the same polynomial sections over two coefficient rings
inside a common overfield. Only the coefficients need to be lifted. -/
noncomputable section
set_option maxHeartbeats 100000
namespace JSP1045.Prym.Embedding
open AlgebraicGeometry CategoryTheory Limits Scheme Set
open OAI.NumberTheory.Transcendence SFT

variable {R A B C : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
    {X : SchFT R} {Y : SchFT A} {Z : SchFT B} {W : SchFT C}
    {ι : Type} {i : R →+* A} {j : R →+* B} {u : A →+* C} {v : B →+* C}

lemma bridge (a : Cart (Sp.map i) Y X) (b : Cart (Sp.map j) Z X)
    (q : Cart (Sp.map v) W Z) (e : u.comp i = v.comp j) :
    ∃ r : Cart (Sp.map u) W Y, r.hom ≫ a.hom = q.hom ≫ b.hom := by
  let t := Y.cart (Sp.map u)
  have ee : Sp.map v ≫ Sp.map j = Sp.map u ≫ Sp.map i := by
    rw [← Sp.map_comp,← Sp.map_comp,e]
  let c := (q.comp b).cast ee
  let d := t.comp a
  let r := ((Cart.ofIso (c.iso d)).comp t).cast (Category.id_comp _)
  refine ⟨r,?_⟩
  dsimp only [r,Cart.cast_hom,Cart.comp_hom]
  rw [Category.assoc]
  exact c.iso_hom d

lemma pull_twice (D : Embedding X ι) (a : Cart (Sp.map i) Y X) (b : Cart (Sp.map j) Z X)
    (r : Cart (Sp.map u) W Y) (q : Cart (Sp.map v) W Z)
    (e : r.hom ≫ a.hom = q.hom ≫ b.hom) :
    (D.pull a).pull r = (D.pull b).pull q := by
  have hL : ((D.pull a).pull r).L = ((D.pull b).pull q).L := by
    change r.hom.lineMap (a.hom.lineMap D.L) = q.hom.lineMap (b.hom.lineMap D.L)
    rw [← MonoidHom.comp_apply,← Hom.comp_lineMap,e,Hom.comp_lineMap,MonoidHom.comp_apply]
  have hA : ((D.pull a).pull r).a = ((D.pull b).pull q).a := by
    funext l
    change r.hom.rawMap (a.hom.rawMap (D.a l)) = q.hom.rawMap (b.hom.rawMap (D.a l))
    rw [← RingHom.comp_apply,← Hom.comp_rawMap,e,Hom.comp_rawMap,RingHom.comp_apply]
  generalize (D.pull a).pull r = p at *
  generalize (D.pull b).pull q = s at *
  cases p; cases s
  dsimp at hL hA
  cases hL;cases hA;rfl

lemma compare (D : Embedding X ι) (a : Cart (Sp.map i) Y X) (b : Cart (Sp.map j) Z X)
    (q : Cart (Sp.map v) W Z) (e : u.comp i = v.comp j)
    {n : ℕ} {P Q : MvPolynomial ι A} {P' Q' : MvPolynomial ι B} {E : Set X.X}
    (ep : MvPolynomial.map u P = MvPolynomial.map v P')
    (eq : MvPolynomial.map u Q = MvPolynomial.map v Q')
    (h : (D.pull a).success n P Q (a.hom ⁻¹' E)) :
    ((D.pull b).pull q).success n (MvPolynomial.map v P') (MvPolynomial.map v Q')
      (q.hom ⁻¹' (b.hom ⁻¹' E)) := by
  obtain ⟨r,hr⟩ := bridge a b q e
  have H := (D.pull a).success_pull r h
  have he : r.hom ⁻¹' (a.hom ⁻¹' E) = q.hom ⁻¹' (b.hom ⁻¹' E) := by
    change (r.hom ≫ a.hom) ⁻¹' E = (q.hom ≫ b.hom) ⁻¹' E
    rw [hr]
  rwa [D.pull_twice a b r q hr,ep,eq,he] at H

lemma polynomial_lift {P : MvPolynomial ι A} {n : ℕ}
    (hp : P.IsHomogeneous n) (hv : Function.Injective v)
    (hc : (↑(MvPolynomial.map u P).coeffs : Set C) ⊆ range v) :
    ∃ Q : MvPolynomial ι B, Q.IsHomogeneous n ∧ MvPolynomial.map u P = MvPolynomial.map v Q := by
  obtain ⟨Q,e⟩ := MvPolynomial.mem_range_map_iff_coeffs_subset.mpr hc
  exact ⟨Q,MvPolynomial.IsHomogeneous.of_map hv (e.symm ▸ hp.map u),e.symm⟩

end JSP1045.Prym.Embedding
#print axioms JSP1045.Prym.Embedding.compare
