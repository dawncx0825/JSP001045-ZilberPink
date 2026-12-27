import JSP1045.PrymNodePencil

/-! The transverse part of the plane contains a principal
neighbourhood of the entire central family. -/
noncomputable section
set_option maxHeartbeats 240000
namespace JSP1045.Prym.NodeOrbit.Moving
open AlgebraicGeometry CategoryTheory Set Scheme SFT
open OAI.NumberTheory.Transcendence

variable {R A : Type} [CommRing R] [CommRing A] {I : Type}
    {X : SNC R} {z : I → (base (Sp R) ⟶ X.U)} {N : ℕ}
    {b : (Sp R).pt ℂ} (M : Moving X z N b) {Y : SchFT A} {f : R →+* A}
    (r : Cart (Sp.map f) Y X.bar) {e : A →+* R} {p q : A}

lemma at_center {Z : SchFT R} (a : Cart (Sp.map e) Z Y)
    (ep : e p = 0) (eq : e q = 0) :
    a.hom.rawMap ((M.m.D.pull r).eval (M.pencil f p q)) =
      (a.hom ≫ r.hom).rawMap M.m.s := by
  rw [M.evaluate,map_add,map_add,map_mul,map_mul,← Hom.comp_spCoord,
    ← Hom.comp_spCoord,a.over,Hom.spCoord_comp_map,Hom.spCoord_comp_map,ep,eq,
    map_zero,mul_zero,mul_zero,add_zero,add_zero,Hom.comp_rawMap,RingHom.comp_apply]

lemma center_transverse {Z : SchFT R} (a : Cart (Sp.map e) Z Y)
    (ep : e p = 0) (eq : e q = 0) :
    Transverse Z.π (a.hom.lineMap ((M.m.D.pull r).L^M.m.n))
      (a.hom.rawMap ((M.m.D.pull r).eval (M.pencil f p q)))
      (a.hom.rawMap ((M.m.D.pull r).eval (MvPolynomial.map f M.m.Q))) := by
  rw [M.at_center r a ep eq,Embedding.pull_eval]
  have h := M.m.transverse.pull (a.comp r).pb
  change Transverse Z.π ((a.hom ≫ r.hom).lineMap (M.m.D.L^M.m.n))
    ((a.hom ≫ r.hom).rawMap M.m.s) ((a.hom ≫ r.hom).rawMap M.m.h) at h
  rw [Hom.comp_lineMap,MonoidHom.comp_apply,map_pow r.hom.lineMap,
    Hom.comp_rawMap,RingHom.comp_apply,RingHom.comp_apply] at h
  rw [Hom.comp_rawMap,RingHom.comp_apply]
  exact h

theorem surround [Smooth Y.π] [IsProper Y.π] (he : Function.Surjective e)
    (ep : e p = 0) (eq : e q = 0) :
    ∃ w : A, e w = 1 ∧ ∀ (B : Type) (_ : CommRing B) (u : A →+* B),
      IsUnit (u w) → ∀ (Z : SchFT B) (a : Cart (Sp.map u) Z Y),
        ((M.m.D.pull r).pull a).success M.m.n (MvPolynomial.map u (M.pencil f p q))
          (MvPolynomial.map u (MvPolynomial.map f M.m.Q))
          (a.hom ⁻¹' (r.hom ⁻¹' (range X.j.hom)ᶜ)) := by
  have ha := (M.m.D.pull r).ample.pow M.m.pos
  have hs := (M.m.D.pull r).reg (M.homogeneous f p q)
  have hh := (M.m.D.pull r).reg (M.m.hq.map f)
  rw [pow_mul] at hh
  let a := Y.cart (Sp.map e)
  obtain ⟨U,hU,good⟩ := Transverse.spread_open hs hh a.pb (M.center_transverse r a ep eq)
  obtain ⟨w,hw,sub⟩ := principal_around he hU
  refine ⟨w,hw,fun B _ u hu Z t => ?_⟩
  rw [Embedding.success,Embedding.pull_eval,Embedding.pull_eval]
  have ht := Transverse.pull_good ha hs hh t.pb ((preimage_mono (sub B _ u hu)).trans good)
  rw [map_pow] at ht
  exact ⟨ht,fun x hx => mt (t.hom.isUnit_rawMap _ _).mp (M.fixed r p q _ hx)⟩

end JSP1045.Prym.NodeOrbit.Moving
#print axioms JSP1045.Prym.NodeOrbit.Moving.surround
