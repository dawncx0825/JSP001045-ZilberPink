import JSP1045.PrymNearBoundary
import JSP1045.PrymActualCentral

/-! A single comparison over the zero scheme, used at all central parameters. -/
noncomputable section
set_option maxHeartbeats 290000
namespace JSP1045.Prym
open AlgebraicGeometry CategoryTheory Scheme Function Set
open OAI.NumberTheory.Transcendence Cell PeriodBounds.MarkedSystems Betti
open OAI.AlgebraicGeometry.ZilberPink Jacobi
open Central Near

lemma through {X Y T : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace T]
    {j : X → Y} (hj : Topology.IsEmbedding j) (g : C(T,Y)) (sub : ∀ t, g t ∈ range j) :
    ∃ f : C(T,X), ∀ t, j (f t) = g t := by
  choose f e using sub
  have : Continuous f := hj.continuous_iff.mpr (show Continuous (j ∘ f) by
    rw [show j ∘ f = g from funext e]; exact g.continuous)
  exact ⟨⟨f,this⟩,e⟩

lemma closed_slice {R : Type} [CommRing R] (t : R) :
    ∃ (A : Type) (_ : CommRing A) (r : R →+* A), r t = 0 ∧ IsClosedImmersion (Sp.map r) ∧
      ∀ x : (Sp R).pt ℂ, x.eval (Sp.raw t) = 0 → x ∈ range (Sp.map r).pt := by
  let L := Ideal.span {t}
  refine ⟨_,_,Ideal.Quotient.mk L,Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl),
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective,?_⟩
  intro x h
  have he : x.toRingHom t = 0 := (Sp.eval_raw x t).symm.trans h
  have hh : L ≤ RingHom.ker x.toRingHom := by simp [L,Ideal.span_le,he]
  refine ⟨Sp.pt (Ideal.Quotient.lift L x.toRingHom (fun _ h => hh h)),?_⟩
  erw [Sp.map_pt, Sp.toRingHom_pt, Ideal.Quotient.lift_comp_mk]
  exact Sp.pt_toRingHom x

namespace WholeCover
variable {K J : Hall} {X : SchFT K.A} {L : X.X.Line} {s h : X.X.Raw}
    {W : BranchSystem L s h X.π} {u : Pass J K} {C : FreeBase (hallChart J) W.ι}
    {F : WholeCover W u C} {hs : L.Reg s} {D : DoubleCover L (s^2)}
    {A : Type} [CommRing A] {r : C.Y.A →+* A} (B : F.Face hs D r)

lemma Face.under : B.a.hom ≫ F.D.p ≫ F.q = B.c.hom ≫ D.p := by
  erw [← Category.assoc,B.root.w,Category.assoc,B.iq,B.previous.pb.w]
  rfl

lemma Face.lift [IsClosedImmersion (Sp.map r)] {T : Type} [TopologicalSpace T]
    (g : C(T,F.curve.X.pt ℂ))
    (sub : ∀ t, F.curve.π.pt (g t) ∈ range (Sp.map r).pt) :
    ∃ f : C(T,B.E.Y.pt ℂ), ∀ t, B.a.hom.pt (f t) = g t := by
  have : IsClosedImmersion B.a.hom :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) B.a.pb.flip inferInstance
  apply through B.a.hom.isEmbedding_pt
  intro t
  obtain ⟨x,ex⟩ := sub t
  let z : F.curve.pt ((Sp.map r).pt x) := ⟨g t,ex.symm⟩
  obtain ⟨v,ev⟩ := (B.a.ptHomeo (show (Sp.map r).pt x = (Sp.map r).pt x from rfl)).surjective z
  exact ⟨v.val,congrArg Subtype.val ev⟩

end WholeCover
end JSP1045.Prym
#print axioms JSP1045.Prym.WholeCover.Face.lift
