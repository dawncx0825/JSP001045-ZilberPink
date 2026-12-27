import JSP1045.PrymNearActual
import JSP1045.PrymNodeEtale

/-! The open curve in the smaller moving family is obtained from its
compact split model by deleting closed families of fixed points. -/
noncomputable section
set_option maxHeartbeats 420000
namespace JSP1045.Prym.NodeOrbit.Family
open AlgebraicGeometry CategoryTheory Scheme SFT Function Set
open OAI.NumberTheory.Transcendence Cell Betti PeriodBounds.MarkedSystems
open Central

variable {K : Hall} {I : Type} {X : SNC K.A}
    {z : I → (base (Sp K.A) ⟶ X.U)} {N : ℕ}
    {M : Moving X z N (Sp.pt K.a.toRingHom)} (F : Family (K := K) M)

abbrev CompleteSplit := DoubleCover F.m.L (F.m.s^2)

lemma complete_split : Nonempty F.CompleteSplit :=
  doubleCover F.m.transverse.ample (F.m.transverse.sr.pow 2)

variable (D : F.CompleteSplit) (E : F.Split)

abbrev openTotal := total (X := F.Z.U) E F.regular
abbrev fullTotal := total (X := F.Z.bar) D F.m.transverse.sr
abbrev openDeck := switch (X := F.Z.U) E F.regular
abbrev fullDeck := switch (X := F.Z.bar) D F.m.transverse.sr

theorem open_part : ∃ j : F.openTotal E ⟶ F.fullTotal D,
    IsOpenImmersion j.hom ∧ Over D F.m.transverse.sr F.Z.j.hom E j.hom := by
  obtain ⟨j,w⟩ := over_exists D F.m.transverse.sr F.Z.j.hom E
  have h : j ≫ D.p ≫ F.Z.bar.π = E.p ≫ F.Z.U.π := by
    rw [← Category.assoc,w.pb.w,Category.assoc,F.Z.j.over]
  exact ⟨⟨j,h⟩,MorphismProperty.of_isPullback (P := @IsOpenImmersion) w.pb.flip inferInstance,w⟩

lemma full_fixed (x : (F.fullTotal D).X.pt ℂ) :
    (F.fullDeck D).hom.pt x = x ↔ ¬ IsUnit (F.m.s (D.p x.support)) := by
  have q := D.universal.pt_deck x
  have u := D.universal.toRoot.unit_iff x.support
  rw [Pi.pow_apply,isUnit_pow_iff (by decide : 2 ≠ 0)] at u
  constructor
  · intro e
    have h : ((F.fullDeck D).hom.pt x).eval D.y = -x.eval D.y := q.2
    rw [e,eq_neg_iff_add_eq_zero,← two_mul] at h
    exact fun w => (x.eval_eq_zero_iff D.y).mp
      ((mul_eq_zero.mp h).resolve_left two_ne_zero) (u.mpr w)
  intro n
  have hy := (x.eval_eq_zero_iff D.y).mpr (mt u.mp n)
  apply D.universal.pt_ext _ _ q.1
  exact q.2.trans ((congrArg Neg.neg hy).trans ((neg_zero : -(0 : ℂ) = 0).trans hy.symm))

theorem open_fixed (dim : ∀ x, X.U.π.rdim x = 1)
    {j : F.openTotal E ⟶ F.fullTotal D} [IsOpenImmersion j.hom]
    (co : Over D F.m.transverse.sr F.Z.j.hom E j.hom) :
    IsClosed {x : (F.fullTotal D).X.pt ℂ |
      x ∈ range j.hom.pt ∧ (F.fullDeck D).hom.pt x = x} ∧
    ∀ x : (F.fullTotal D).X.pt ℂ, x ∉ range j.hom.pt → (F.fullDeck D).hom.pt x = x := by
  obtain ⟨_,_⟩ := F.projective_nodes dim E
  have pr : IsProper (nodes (X := F.Z.U) E F.regular).π := IsProjective.isProper _
  have cl := closed_meet F.Z.j E F.m.transverse
    (two_raw (K := F.a.J) _ (node E F.regular ≫ F.Z.U.π)) pr
  have r : range (j.hom.pt (A := ℂ)) = D.p.pt ⁻¹' range F.Z.j.hom.pt := by
    erw [j.hom.range_pt_support,F.Z.j.hom.range_pt_support,SFT.range_cart_sq co.pb] <;> rfl
  constructor
  · rw [r]
    simp only [F.full_fixed D]
    exact cl.preimage D.p.continuous_pt
  intro x n
  rw [r,F.Z.j.hom.range_pt_support] at n
  exact (F.full_fixed D x).mpr (F.m.boundary _ n)

theorem open_stable [StiffGeometry] (dim : ∀ x, X.U.π.rdim x = 1)
    {B : Type} [TopologicalSpace B] (f : C(B,(Sp F.a.J.A).pt ℂ)) :
    Stable (X := F.Z.U) E F.regular f := by
  obtain ⟨D⟩ := F.complete_split
  obtain ⟨j,op,co⟩ := F.open_part D E
  obtain ⟨et,pr⟩ := F.projective_nodes dim E
  have proper : IsProper (nodes (X := F.Z.U) E F.regular).π := IsProjective.isProper _
  apply stable
  · exact SFT.rigid_of_sncAt f F.Z.j
      (fun _ _ => F.Z.snc.sncAt _) (fun p => ∀ i, ¬ p i) F.Z.range
  · exact rigid_split F.Z.j D E F.m.transverse f j co.pb F.m.boundary
      (two_raw (K := F.a.J) _ (node E F.regular ≫ F.Z.U.π)) proper
  · exact SFT.rigid_of_smooth (X := nodes (X := F.Z.U) E F.regular) f

end JSP1045.Prym.NodeOrbit.Family
#print axioms JSP1045.Prym.NodeOrbit.Family.open_fixed
#print axioms JSP1045.Prym.NodeOrbit.Family.open_stable
