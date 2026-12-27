import JSP1045.PrymDivNecessary
import JSP1045.PrymDivCart

/-! Smooth interior families map to the exact good open, including
parameters not contained in a chosen principal subopen. -/
noncomputable section
set_option maxHeartbeats 115000
namespace JSP1045.Prym.BranchSystem
open AlgebraicGeometry CategoryTheory Limits Scheme
open OAI.NumberTheory.Transcendence

variable {R B : Type} [CommRing R] [CommRing B] {X : SchFT R} {Y : SchFT ℂ}
    {L : X.X.Line} {s h : X.X.Raw} (W : BranchSystem L s h X.π)
    {σ : R →+* ℂ} (b : SFT.Cart (Sp.map σ) Y X)

lemma good_of_smooth [Smooth X.π] {T : Scheme.{0}} {q : T ⟶ X.X} {p : T ⟶ Sp B}
    {r : R →+* B} (sq : IsPullback q p X.π (Sp.map r)) (c : W.ι → B)
    (E : DoubleCover (q.lineMap L) (p.linCombo c (fun j => q.rawMap (W.w j))))
    (sm : Smooth (E.p ≫ p)) (τ : B →+* ℂ) (e : τ.comp r = σ) :
    τ ∘ c ∈ (W.pull b.pb).good := by
  have he : Y.π ≫ Sp.map σ = (Y.π ≫ Sp.map τ) ≫ Sp.map r := by
    rw [Category.assoc,← Sp.map_comp,e]
  let j := sq.lift b.hom (Y.π ≫ Sp.map τ) (b.pb.w.trans he)
  have eq : j ≫ q = b.hom := sq.lift_fst ..
  have jp : j ≫ p = Y.π ≫ Sp.map τ := sq.lift_snd ..
  have hj : IsPullback j Y.π p (Sp.map τ) := by
    apply IsPullback.of_right _ jp sq
    rw [eq,← Sp.map_comp,e]
    exact b.pb
  have hpb := IsPullback.of_hasPullback E.p j
  have hs : Smooth (pullback.snd E.p j ≫ Y.π) :=
    MorphismProperty.of_isPullback (hpb.paste_vert hj) sm
  have : Smooth Y.π := MorphismProperty.of_isPullback b.pb inferInstance
  have rt := E.universal.baseChange hpb
  have ed : j.rawMap (p.linCombo c (fun i => q.rawMap (W.w i))) =
      (W.pull b.pb).sectionAt (τ ∘ c) := by
    rw [Hom.rawMap_linCombo _ _ _ _ _ τ jp]
    simp only [← RingHom.comp_apply,← Hom.comp_rawMap,eq]
    rfl
  have el : j.lineMap (q.lineMap L) = b.hom.lineMap L := by rw [← eq]; simp
  rw [ed,el] at rt
  have hr := (W.pull b.pb).reg (τ ∘ c)
  have su := rt.surjective hr
  intro x
  obtain ⟨z,rfl⟩ := (pullback.snd E.p j).surjective x
  have two (x : Y.X) : IsUnit (2 : Y.X.Os x) := by
    simpa only [map_ofNat] using
      (isUnit_iff_ne_zero.mpr (two_ne_zero : (2 : ℂ) ≠ 0)).map (Y.π.pt (Y.X.ptOs x)).toRingHom
  exact rt.simple_branch hr (Y.π.smoothAt _) (Hom.smoothAt _ z) (two _)

end JSP1045.Prym.BranchSystem
#print axioms JSP1045.Prym.BranchSystem.good_of_smooth
