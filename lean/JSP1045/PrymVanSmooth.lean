import JSP1045.PrymDivLocus
import JSP1045.PrymDivTransfer
import JSP1045.PrymDivFiber
import JSP1045.PrymVanActual

/-! Smoothness of the projection of the actual linear system at the
smooth points of the corresponding fiber. -/
noncomputable section
namespace JSP1045.Prym.BranchSystem
open AlgebraicGeometry CategoryTheory Scheme
open OAI.NumberTheory.Transcendence Analytic
open DoubleCover

variable {R : Type} [CommRing R] {X : SchFT R} {Y : SchFT ℂ}
    {L : X.X.Line} {s h : X.X.Raw} (W : BranchSystem L s h X.π)
    {σ : R →+* ℂ} (b : SFT.Cart (Sp.map σ) Y X)

abbrev paramMap := AffineSpace.map W.ι X.π
abbrev forgetParam := 𝔸(W.ι;X.X) ↘ X.X
abbrev system := DoubleCover (W.forgetParam.lineMap L) (delta W.w)

lemma line_square (v : W.ι → ℂ) :
    ∃ j : Y.X ⟶ 𝔸(W.ι;X.X), IsPullback j Y.π W.paramMap
      (AffineSpace.pt (Sp.pt σ) v).hom ∧ j ≫ W.forgetParam = b.hom ∧
      j.rawMap (delta W.w) = (W.pull b.pb).sectionAt v ∧
      ∀ x : Y.ratPt, j.pt x.val = AffineSpace.pt (points b x).val v := by
  let a := (AffineSpace.pt (Sp.pt σ) v).hom
  let P := (AffineSpace.isPullback_map (n := W.ι) X.π).flip
  have e : b.hom ≫ X.π = (Y.π ≫ a) ≫ (𝔸(W.ι;Sp R) ↘ Sp R) := by
    rw [Category.assoc,show a ≫ _ = Sp.map σ from
      congrArg pt.hom (AffineSpace.pt_over ..)]
    exact b.pb.w
  let j := P.lift _ _ e
  have r : j ≫ W.forgetParam = b.hom := P.lift_fst ..
  have t : j ≫ W.paramMap = Y.π ≫ a := P.lift_snd ..
  have sq : IsPullback j Y.π W.paramMap a := by
    apply IsPullback.of_right _ t P
    rw [r,show a ≫ _ = Sp.map σ from congrArg pt.hom (AffineSpace.pt_over ..)]
    exact b.pb
  refine ⟨j,sq,r,?_,?_⟩
  · have m (i) : j.rawMap (AffineSpace.raw X.X i) = Y.π.spCoord (v i) := by
      rw [← AffineSpace.rawMap_map X.π i,← RingHom.comp_apply,← Hom.comp_rawMap,
        show j ≫ _ = _ from t,Hom.comp_rawMap,RingHom.comp_apply]
      have h : a.rawMap (AffineSpace.raw (Sp R) i) = Sp.raw (v i) := by
        rw [← AffineSpace.raw_ptCoord,AffineSpace.ptCoord_pt]
      rw [h];rfl
    simp only [delta,map_sum,map_mul,m,← RingHom.comp_apply,← Hom.comp_rawMap]
    unfold sectionAt Hom.linCombo
    apply Finset.sum_congr rfl
    intro i _
    rw [show j ≫ _ = _ from r];rfl
  · intro x
    apply AffineSpace.pt_ext
    · rw [AffineSpace.pt_over,← pt.pt_comp,show j ≫ _ = _ from r];rfl
    · intro i
      rw [← AffineSpace.eval_raw,← AffineSpace.rawMap_map X.π,← pt.eval_pt,← pt.pt_comp,
        show j ≫ _ = _ from t,pt.pt_comp,x.prop,show a.pt _ = _ from pt.pt_hom_id _,
        AffineSpace.eval_raw,AffineSpace.ptCoord_pt,AffineSpace.ptCoord_pt]

variable [Smooth X.π]

lemma param_smooth : Smooth W.paramMap :=
  MorphismProperty.of_isPullback (P := @Smooth)
    (AffineSpace.isPullback_map (n := W.ι) X.π).flip inferInstance

lemma branch_simple (v : W.ι → ℂ) (x : Y.ratPt)
    (hs : x.val.support ∈ simpleAt Y.π ((W.pull b.pb).sectionAt v)) :
    (AffineSpace.pt (points b x).val v).support ∈ simpleAt W.paramMap (delta W.w) := by
  have := W.param_smooth
  obtain ⟨j,sq,-,eq,ex⟩ := W.line_square b v
  rw [← ex,pt.support_pt]
  intro n
  rw [← eq] at hs
  exact Transverse.coord_down sq.w _
    (hs (mt (j.isUnit_rawMap (delta W.w) x.val.support).mp n))

variable [IsLocallyNoetherian X.X]
    (D : W.system)

lemma smooth_on_cover (z : D.Y.pt ℂ)
    (hs : (D.p.pt z).support ∈ simpleAt W.paramMap (delta W.w)) :
    (D.p ≫ W.paramMap).SmoothAt z.support := by
  have := W.param_smooth
  have hd := delta_regular W.w W.gen.reg
  have := LocallyOfFiniteType.isLocallyNoetherian W.forgetParam
  rw [pt.support_pt] at hs
  by_cases h : IsUnit (delta W.w (D.p z.support))
  · have two : IsUnit (2 : 𝔸(W.ι;X.X).Os (D.p z.support)) := by
      have h2 := ((D.p.pt z).eval_ne_zero_iff 2).mp (by rw [map_ofNat];norm_num)
      exact h2
    exact (D.universal.etale hd h two).smoothAt.comp (W.paramMap.smoothAt _)
  · exact (D.universal.ramified hd h (hs h)).1.smoothAt

lemma smooth_fiber (z : Space X.π (Sp.pt σ) D)
    (x : Y.ratPt) (hx : curve X.π (Sp.pt σ) D z = points b x)
    (hs : x.val.support ∈ simpleAt Y.π
      ((W.pull b.pb).sectionAt (params X.π (Sp.pt σ) D z))) :
    (D.p ≫ W.paramMap).SmoothAt z.val.support := by
  apply W.smooth_on_cover
  have p := W.branch_simple b _ x hs
  rw [← hx] at p
  change (AffineSpace.pt (W.forgetParam.pt (D.p.pt z.val))
    (AffineSpace.ptCoord (D.p.pt z.val))).support ∈ _ at p
  rwa [AffineSpace.pt_ptCoord] at p

lemma smooth_good (z : Space X.π (Sp.pt σ) D)
    (h : params X.π (Sp.pt σ) D z ∈ (W.pull b.pb).good) :
    (D.p ≫ W.paramMap).SmoothAt z.val.support := by
  obtain ⟨x,hx⟩ := (points b).surjective (curve X.π (Sp.pt σ) D z)
  exact W.smooth_fiber b D z x hx.symm (h x.val.support)

end JSP1045.Prym.BranchSystem
#print axioms JSP1045.Prym.BranchSystem.smooth_good
