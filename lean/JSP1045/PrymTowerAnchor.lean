import JSP1045.PrymNodeUniversal

/-! Comparing the zero set on the central fiber with the actual node
scheme. No injectivity of the anchor of the expanded family is used. -/
noncomputable section
namespace JSP1045.Prym.NodeOrbit
open AlgebraicGeometry CategoryTheory Set SFT
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems Central

variable {K V : Hall} {I : Type} {X : SNC K.A}
    {z : I → (base (Sp K.A) ⟶ X.U)} {N : ℕ}
    {M : Moving X z N (Sp.pt K.a.toRingHom)} (F : Family (K := K) M)

lemma Family.centralRoots (Q : F.Split) (e : Pass V F.a.J)
    {Y D : SchFT V.A} (r : Cart (Sp.map e.ψ) Y F.Z.U)
    (u : D ⟶ Y) [IsPreimmersion u.hom]
    (t : Cart (Sp.map e.ψ) D (nodes (X := F.Z.U) Q F.regular))
    (ht : t.Comm r u (glue Q F.regular)) (pe : e.Pointed)
    (nt : Nontrivial (D.pt (V.seat V.a))) :
    Nontrivial ↥(fiberZeros F.Z.bar (F.a.J.seat F.a.J.a) F.m.s ∅) := by
  let a := r.ptEquiv' (e.toHom.seatOfEq pe.anchored)
  let j : D.pt (V.seat V.a) → F.Z.bar.pt (F.a.J.seat F.a.J.a) :=
    fun x => F.Z.j.pt (a (u.pt x))
  have inj : Function.Injective j :=
    (SFT.Hom.injective_pt _).comp (a.injective.comp (SFT.Hom.injective_pt _))
  have h (x) : j x ∈ fiberZeros F.Z.bar (F.a.J.seat F.a.J.a) F.m.s ∅ := by
    refine ⟨notMem_empty _,((j x).val.eval_eq_zero_iff F.m.s).mp ?_⟩
    change (F.Z.j.hom.pt (r.hom.pt (u.pt x).val)).eval F.m.s = 0
    rw [Scheme.pt.eval_pt,Scheme.pt.eval_pt]
    exact ((glue_exact (X := F.Z.U) Q F.regular).pull ht).on_fiber _ |>.mp ⟨x,rfl⟩
  exact (show Function.Injective (fun x => (⟨j x,h x⟩ :
    ↥(fiberZeros F.Z.bar (F.a.J.seat F.a.J.a) F.m.s ∅))) from
      fun _ _ he => inj (congrArg Subtype.val he)).nontrivial

lemma Family.centralNodes (Q : F.Split) (e : Pass V F.a.J)
    {Y D : SchFT V.A} (r : Cart (Sp.map e.ψ) Y F.Z.U)
    (u : D ⟶ Y) (t : Cart (Sp.map e.ψ) D (nodes (X := F.Z.U) Q F.regular))
    (ht : t.Comm r u (glue Q F.regular)) (pe : e.Pointed)
    (nt : Nontrivial ↥(fiberZeros X.U (K.seat K.a) (X.j.hom.rawMap M.m.s) ∅)) :
    Nontrivial (D.pt (V.seat V.a)) := by
  let b := X.j.hom.rawMap M.m.s
  let a := (F.ambient e r).ptEquiv' ((F.a.proj.comp e).toHom.seatOfEq
    (F.a.proj_pt.comp pe).anchored)
  have eq (i : Bool) : V.a ((F.a.loc.comp e).ψ (MvPolynomial.X i)) = 0 := by
    rw [HallTile.pointed_comm (u := F.a.loc.comp e) (F.a.marked.comp pe)]
    change K.a (origin K (MvPolynomial.X i)) = 0
    rw [show origin K (MvPolynomial.X i) = 0 from MvPolynomial.eval_X _,map_zero]
  have h (x : ↥(fiberZeros X.U (K.seat K.a) b ∅)) : a.symm x.val ∈ range u.pt := by
    have hx := (x.val.val.eval_eq_zero_iff b).mpr x.prop.2
    rw [← a.apply_symm_apply x.val] at hx
    rw [((glue_exact (X := F.Z.U) Q F.regular).pull ht).on_fiber,F.local_eq e r,
      restriction,map_add,map_add,map_mul,map_mul,Scheme.Hom.eval_spCoord,
      Scheme.Hom.eval_spCoord,(a.symm x.val).property]
    change _ + _ * (Sp.pt V.a.toRingHom).toRingHom _ +
      _ * (Sp.pt V.a.toRingHom).toRingHom _ = 0
    rw [Sp.toRingHom_pt]
    simp only [Sol.coe_toRingHom,eq,mul_zero,add_zero,← Scheme.pt.eval_pt]
    rw [Scheme.pt.eval_pt X.j.hom]
    exact hx
  choose f hf using h
  apply (show Function.Injective f from ?_).nontrivial
  intro x y he
  apply Subtype.ext
  apply a.symm.injective
  rw [← hf,← hf,he]

end JSP1045.Prym.NodeOrbit
#print axioms JSP1045.Prym.NodeOrbit.Family.centralRoots
#print axioms JSP1045.Prym.NodeOrbit.Family.centralNodes
