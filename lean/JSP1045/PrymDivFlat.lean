import JSP1045.PrymDivFrame

/-! The square-root scheme is finite flat of constant rank two,
and therefore surjective. -/
noncomputable section
set_option maxHeartbeats 64000
namespace JSP1045.Prym.RootUniversal
open AlgebraicGeometry CategoryTheory Limits
open OAI.NumberTheory.Transcendence

variable {X Y : Scheme.{0}} {L : X.Line} {d : X.Raw} {p : Y ⟶ X} {y : Y.Raw}
    (h : RootUniversal L d p y) (hd : (L^2).Reg d)
include h hd

lemma local_rank {R : Type} [CommRing R] (j : Sp R ⟶ X)
    (u : (Sp R).Rawˣ) (hu : (j.lineMap L).Reg u.val) :
    IsFinite (pullback.snd p j) ∧ Flat (pullback.snd p j) ∧
    ∀ x, (pullback.snd p j).finrank x = 2 := by
  have h' := h.baseChange (IsPullback.of_hasPullback p j)
  obtain ⟨a,e,_,he,_⟩ := h'.affineChart (by simpa using hd.pull j) u hu
  rw [← he]
  refine ⟨inferInstance,inferInstance,fun x => ?_⟩
  rw [Scheme.Hom.finrank_comp_left_of_isIso,Quad.pi_rank]

set_option backward.isDefEq.respectTransparency false in
theorem finite_flat : IsFinite p ∧ Flat p := by
  choose R j hj hj' hu using frame_near L
  choose u hu using hu
  let C : X.OpenCover := Scheme.Cover.mkOfCovers X (fun x => Sp (R x)) j
    (fun x => ⟨x,hj' x⟩)
  exact ⟨IsZariskiLocalAtTarget.of_openCover (P := @IsFinite) (f := p) C
      (fun x => (h.local_rank hd (j x) (u x) (hu x)).1),
    IsZariskiLocalAtTarget.of_openCover (P := @Flat) (f := p) C
      (fun x => (h.local_rank hd (j x) (u x) (hu x)).2.1)⟩

theorem rank (x : X) : p.finrank x = 2 := by
  obtain ⟨_,_⟩ := h.finite_flat hd
  obtain ⟨R,j,_,⟨z,rfl⟩,u,hu⟩ := frame_near L x
  rw [← Scheme.Hom.finrank_pullback_snd]
  exact (h.local_rank hd j u hu).2.2 z

theorem surjective : Surjective p := by
  obtain ⟨_,_⟩ := h.finite_flat hd
  apply (Scheme.Hom.one_le_finrank_iff_surjective p).mp
  intro x
  rw [h.rank hd]
  exact one_le_two

end JSP1045.Prym.RootUniversal
#print axioms JSP1045.Prym.RootUniversal.finite_flat
#print axioms JSP1045.Prym.RootUniversal.rank
#print axioms JSP1045.Prym.RootUniversal.surjective
