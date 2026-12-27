import JSP1045.PrymDivWinGerm
set_option linter.unusedSectionVars false
/-! Realize the transition on the common analytic patch, then use
path connectedness of its trace in each component of the fibre. -/
noncomputable section
set_option maxHeartbeats 550000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite Function Filter Topology
open OAI.NumberTheory.Transcendence Geo Cx Cell LogFam Betti Analytic
variable {R : Type} [CommRing R] {Z : SchFT R} (σ : R →+* ℂ)
    {U V : Opens Z.X} {u w : (omega Z).Raw} {g : Z.X.Raw}
    (a : Patched (od Z) U V u w g)
local notation "B" => Z.baseChange (Sp.map σ)
local notation "j₀" => Z.cart (Sp.map σ)
local notation "idC" => RingHom.id ℂ
local notation "s₀" => Sp.pt (RingHom.id ℂ)
local notation "e₀" => hol_pt_comp (RingHom.id_comp σ)
local notation "coh" X:arg => (cochain ℂ (X.pt s₀))

section
variable {X Y D : SchFT ℂ} {j : X ⟶ Z.baseChange (Sp.map σ)}
    {r : Y ⟶ Z.baseChange (Sp.map σ)} {t : D ⟶ Z.baseChange (Sp.map σ)}
    (k : Sh.Piece (chartArrow σ j).base (part U) (Sh.const (TopSite X.X) Unit))
    (l : Sh.Piece (chartArrow σ r).base (part V) (Sh.const (TopSite Y.X) Unit))
    (s : Sh.Piece (chartArrow σ t).base (part (U ⊓ V)) (Sh.const (TopSite D.X) Unit))

include k l s in
lemma crossing_form (i : D ⟶ X) (v : D ⟶ Y) (ei : i ≫ j = t) (ev : v ≫ r = t) :
    Form.pullGlobal (i.an s₀) (smoothAtAn _ i) (asForm idC (readOne σ j k a.l.regular)) -
      Form.pullGlobal (v.an s₀) (smoothAtAn _ v) (asForm idC (readOne σ r l a.r.regular)) =
      Form.d (asForm idC (readZero σ t s a.reg)) := by
  rw [Geo.pull_asForm,Geo.pull_asForm,← map_sub,← asForm_d _ (show (0:ℤ)+1=1 from rfl)]
  refine congrArg (asForm idC) ?_
  have h := window_diff (verticalArrow i) (verticalArrow v)
    ((chart_comp σ j i).trans (congrArg (chartArrow σ) ei))
    ((chart_comp σ r v).trans (congrArg (chartArrow σ) ev))
    k l s _ _ _ a.differential
  unfold readOne readZero
  rw [← vertical_apply,← vertical_apply,← map_sub,Cx.Hom.comm]
  exact congrArg ((ordinaryGamma D).hom.f 1) h

lemma localArrow_comp (i : D ⟶ X) (ei : i ≫ j = t) :
    (localArrow σ j).comp (i.an s₀) = localArrow σ t := by
  subst t
  rw [localArrow,localArrow,SFT.comp_an]
  rfl

include k l s in
theorem crossing [Smooth D.π]
    (i : D ⟶ X) (v : D ⟶ Y) (ei : i ≫ j = t) (ev : v ≫ r = t)
    {c d : (cochain ℂ (Z.pt (Sp.pt σ))).E 1}
    (hc : (cochain ℂ (Z.pt (Sp.pt σ))).Cycle c)
    (hd : (cochain ℂ (Z.pt (Sp.pt σ))).Cycle d)
    (ec : (restrictSmooth ℂ _).f 1 ((Betti.pull ℂ (localArrow σ j)).f 1 c) =
        Form.integralCochain 1 (asForm idC (readOne σ j k a.l.regular)))
    (ed : (restrictSmooth ℂ _).f 1 ((Betti.pull ℂ (localArrow σ r)).f 1 d) =
        Form.integralCochain 1 (asForm idC (readOne σ r l a.r.regular)))
    {x y : D.pt s₀} (p : Path x y) :
    pathEval (p.map (localArrow σ t).continuous) c -
      pathEval (p.map (localArrow σ t).continuous) d =
      (localArrow σ t y).val.eval g - (localArrow σ t x).val.eval g := by
  have : MetrizableSpace (D.pt s₀) := SASpace.metrizable Set.univ _
  have h := transition_increment (hc.map _) (hd.map _) ec ed (i.an s₀) (v.an s₀)
    (smoothAtAn _ i) (smoothAtAn _ v) _ (crossing_form σ a k l s i v ei ev) p
  rw [pathEval_pull,pathEval_pull,readZero_value,readZero_value] at h
  refine Eq.trans ?_ h
  apply congrArg₂ (· - ·)
  · exact DFunLike.congr_fun (pathEval_congr
      (fun z => DFunLike.congr_fun (localArrow_comp σ i ei).symm (p z))) c
  · exact DFunLike.congr_fun (pathEval_congr
      (fun z => DFunLike.congr_fun (localArrow_comp σ v ev).symm (p z))) d
end

def patchOpen (U : Z.X.Opens) : (B).X.Opens := (j₀).hom ⁻¹ᵁ U
abbrev patchInc (U : Z.X.Opens) := (B).openImm (patchOpen (Z := Z) σ U)
def patchPiece (U : Z.X.Opens) := windowPiece (U := U) (chartArrow σ (patchInc (Z := Z) σ U))
  (fun x => x.property)

lemma patch_range (U : Z.X.Opens) :
    Set.range (localArrow σ (patchInc (Z := Z) σ U)) =
      {x : Z.pt (Sp.pt σ) | x.val.support ∈ U} := by
  ext x
  obtain ⟨y,rfl⟩ := ((j₀).ptHomeo e₀).surjective x
  change (∃ z, (j₀).ptHomeo e₀ ((patchInc (Z := Z) σ U).pt z) = (j₀).ptHomeo e₀ y) ↔
    y.val.support ∈ patchOpen (Z := Z) σ U
  simp only [((j₀).ptHomeo e₀).injective.eq_iff]
  exact SFT.mem_range_openImm _ y


variable [Smooth Z.π] [Geo.Comparison]

lemma patch_smooth (U : Z.X.Opens) :
    Smooth ((B).openSub (patchOpen (Z := Z) σ U)).π := by
  have : Smooth (B).π := MorphismProperty.of_isPullback
    (P := @Smooth) (j₀).pb (inferInstanceAs (Smooth Z.π))
  exact inferInstanceAs (Smooth ((patchOpen (Z := Z) σ U).ι ≫ (B).π))

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.crossing
#print axioms JSP1045.Prym.Graph.patch_range
end




