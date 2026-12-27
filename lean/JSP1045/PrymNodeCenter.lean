import JSP1045.PrymNodeScalar
import JSP1045.PrymSeparate

/-! Pulling back to zero on both axes recovers every original section
as an actual section of the intersection scheme. -/
noncomputable section
set_option maxHeartbeats 265000
namespace JSP1045.Prym.NodeOrbit.Family
open AlgebraicGeometry CategoryTheory Set SFT
open OAI.NumberTheory.Transcendence
open PeriodBounds.MarkedSystems Central

variable {K V : Hall} {I : Type} {X : SNC K.A}
    {z : I → (base (Sp K.A) ⟶ X.U)} {N : ℕ}
    {M : Moving X z N (Sp.pt K.a.toRingHom)} (F : Family (K := K) M)
    (e : Pass V F.a.J) {Y D : SchFT V.A} (r : Cart (Sp.map e.ψ) Y F.Z.U)

lemma specialize (hz : ∀ i, e.ψ (F.a.coord i) = 0) :
    r.hom.rawMap F.sectionU =
      (F.ambient e r).hom.rawMap (X.j.hom.rawMap M.m.s) := by
  rw [F.local_eq e r,restriction]
  have h (i) : (F.a.loc.comp e).ψ (MvPolynomial.X i) = 0 := hz i
  rw [h,h,map_zero,mul_zero,mul_zero,add_zero,add_zero]

lemma lift_section (Q : F.Split) (u : D ⟶ Y)
    (t : Cart (Sp.map e.ψ) D (nodes (X := F.Z.U) Q F.regular))
    (ht : t.Comm r u (glue Q F.regular)) (v : base (Sp V.A) ⟶ Y)
    (hv : v.hom.rawMap (r.hom.rawMap F.sectionU) = 0) :
    ∃ y : base (Sp V.A) ⟶ D, y ≫ u = v := by
  let a := v.hom ≫ r.hom
  have h : a.rawMap F.sectionU = 0 := by
    rw [show a = v.hom ≫ r.hom from rfl, Scheme.Hom.comp_rawMap]
    exact hv
  have eq := (agree Q a F.regular (two_raw (K := V) _ (𝟙 _))).mpr h
  let f := (square Q F.regular).lift a a eq
  have hf : f ≫ (glue (X := F.Z.U) Q F.regular).hom = v.hom ≫ r.hom :=
    (square Q F.regular).lift_fst ..
  let j := ht.pb.lift f v.hom hf
  have hj : j ≫ u.hom = v.hom := ht.pb.lift_snd ..
  exact ⟨⟨j,by rw [← u.over,← Category.assoc,hj,v.over]⟩,by apply SFT.Hom.ext';exact hj⟩

theorem initial_marks (Q : F.Split) (u : D ⟶ Y)
    (t : Cart (Sp.map e.ψ) D (nodes (X := F.Z.U) Q F.regular))
    (ht : t.Comm r u (glue Q F.regular)) (hz : ∀ i, e.ψ (F.a.coord i) = 0) :
    ∃ y : I → (base (Sp V.A) ⟶ D),
      ∀ i, (Cart.base _).Comm (F.ambient e r) (y i ≫ u) (z i) := by
  let v i := (Cart.base _).liftMap (F.ambient e r) (z i)
  have hv (i) : (Cart.base _).Comm (F.ambient e r) (v i) (z i) := Cart.comm_liftMap ..
  have h (i) : (v i).hom.rawMap (r.hom.rawMap F.sectionU) = 0 := by
    rw [F.specialize e r hz,← RingHom.comp_apply,← Scheme.Hom.comp_rawMap,(hv i).eq,
      Scheme.Hom.comp_rawMap,RingHom.comp_apply]
    have eq := M.m.mark_zero i
    change ((z i).hom ≫ X.j.hom).rawMap M.m.s = 0 at eq
    rw [Scheme.Hom.comp_rawMap,RingHom.comp_apply] at eq
    rw [eq,map_zero]
  choose y hy using fun i => F.lift_section e r Q u t ht (v i) (h i)
  exact ⟨y,fun i => by rw [hy i];exact hv i⟩

end JSP1045.Prym.NodeOrbit.Family
#print axioms JSP1045.Prym.NodeOrbit.Family.initial_marks
