import JSP1045.PrymVanSmooth
import JSP1045.PrymDivSplit
import OAI.NumberTheory.Transcendence.Curves.Paths.TopRealize

/-! A vanishing packet directly on the analytification of the universal
family, with strong local contractibility of every good fiber. -/
noncomputable section
namespace JSP1045.Prym.BranchSystem
open AlgebraicGeometry CategoryTheory Scheme Set Filter Topology
open OAI.NumberTheory.Transcendence Analytic Betti MumfordTate.M
open DoubleCover

variable {R : Type} [CommRing R] {X : SchFT R} {Y : SchFT ℂ}
    {L : X.X.Line} {s h : X.X.Raw} (W : BranchSystem L s h X.π)
    {σ : R →+* ℂ} (b : SFT.Cart (Sp.map σ) Y X)
    (D : W.system)

abbrev target := 𝔸(W.ι;Sp R) ↘ Sp R

lemma comm_system : (D.p ≫ W.paramMap) ≫ W.target = D.p ≫ W.forgetParam ≫ X.π := by
  rw [Category.assoc,AffineSpace.map_over]

variable {B : Type} [TopologicalSpace B] (e : (W.ι → ℂ) ≃ₜ B)

def projected (σ : R →+* ℂ) : C(Space X.π (Sp.pt σ) D,B) :=
  ⟨_,e.continuous.comp (params X.π (Sp.pt σ) D).continuous⟩

lemma action_formula (z : Space X.π (Sp.pt σ) D) :
    (AffineSpace.anHomeomorph W.ι (Sp.pt σ))
        ((D.p ≫ W.paramMap).an (W.comm_system D) z) = params X.π (Sp.pt σ) D z :=
  funext fun i => AffineSpace.ptCoord_pt_map (D.p.pt z.val) X.π i

lemma can_move (z : Space X.π (Sp.pt σ) D)
    (hs : (D.p ≫ W.paramMap).SmoothAt z.val.support) :
    CanMove (W.projected D e σ) ∅ z := by
  obtain ⟨g,hg,eq⟩ := hs.exists_anOverChart (x := z) (W.comm_system D)
  let v := (AffineSpace.anHomeomorph W.ι (Sp.pt σ)).trans e
  let a := g.toOpenPartialHomeomorph.trans
    (v.prodCongr (Homeomorph.refl _)).toOpenPartialHomeomorph
  refine CanMove.of_prod_left a ⟨hg,trivial⟩ ∅ (Eventually.of_forall fun y => ⟨?_,Iff.rfl⟩)
  change v (g y).1 = e (params X.π (Sp.pt σ) D y)
  rw [eq]
  exact congrArg e (W.action_formula D y)

lemma point_over (z : Space X.π (Sp.pt σ) D) :
    (D.p ≫ W.paramMap).pt z.val =
      AffineSpace.pt (Sp.pt σ) (params X.π (Sp.pt σ) D z) := by
  refine AffineSpace.pt_ext ?_ ?_
  · rw [AffineSpace.pt_over,← pt.pt_comp,W.comm_system]
    exact z.prop
  · intro i
    rw [AffineSpace.ptCoord_pt,pt.pt_comp]
    exact AffineSpace.ptCoord_pt_map _ _ _

variable [Smooth X.π] [IsProper X.π] [IsLocallyNoetherian X.X] [T2Space B]

omit [Smooth X.π] [IsLocallyNoetherian X.X] in
lemma space_sep (σ : R →+* ℂ) : T2Space (Space X.π (Sp.pt σ) D) := by
  have := IsProjective.isProper D.p
  infer_instance

def packet : VanPacket (Space X.π (Sp.pt σ) D) B where
  f := W.projected D e σ
  good := e.symm ⁻¹' (W.pull b.pb).good
  marked := ∅
  proper := e.isProperMap.comp (isProperMap_snd_of_compactSpace.comp
    (proper_curve_params X.π (Sp.pt σ) D))
  sep := W.space_sep D σ
  sep_base := inferInstance
  move z hz := by
    apply W.can_move
    apply W.smooth_good b
    change e.symm (e (params X.π (Sp.pt σ) D z)) ∈ (W.pull b.pb).good at hz
    rwa [e.symm_apply_apply] at hz

abbrev atParam (a : B) := AffineSpace.pt (Sp.pt σ) (e.symm a)

omit [Smooth X.π] [IsProper X.π] [IsLocallyNoetherian X.X] [T2Space B] in
lemma in_fiber (a : B) (z : Space X.π (Sp.pt σ) D) :
    W.projected D e σ z = a ↔ (D.p ≫ W.paramMap).pt z.val = W.atParam e (σ := σ) a := by
  rw [W.point_over]
  change e (params X.π (Sp.pt σ) D z) = a ↔ _
  rw [← e.symm.injective.eq_iff,e.symm_apply_apply]
  exact ⟨fun h => by rw [h],fun h => by
    simpa only [atParam,AffineSpace.ptCoord_pt] using congrArg AffineSpace.ptCoord h⟩

abbrev above (a : B) := (D.p ≫ W.paramMap).An (W.atParam e (σ := σ) a)

def intoSpace {a : B} (z : W.above D e (σ := σ) a) : Space X.π (Sp.pt σ) D :=
  ⟨z.val,by
    rw [← W.comm_system D,pt.pt_comp,z.prop,atParam,AffineSpace.pt_over]⟩

lemma fiber_slc (a : (W.packet b D e).good) :
    StronglyLocallyContractibleSpace ((W.packet b D e).Y a) := by
  let Z := W.above D e (σ := σ) a.val
  have : CManifold Z := by
    constructor
    intro x
    let y := W.intoSpace D e x
    have h : W.projected D e σ y = a.val := (W.in_fiber D e a.val y).mpr x.prop
    have he : params X.π (Sp.pt σ) D y = e.symm a.val :=
      (e.symm_apply_apply _).symm.trans (congrArg e.symm h)
    have hs : (D.p ≫ W.paramMap).SmoothAt x.val.support :=
      W.smooth_good b D y (he.symm ▸ (show e.symm a.val ∈ (W.pull b.pb).good from a.prop))
    exact ⟨_,hs.hasDim_an (x := x)⟩
  have : StronglyLocallyContractibleSpace Z := CManifold.slc _
  let k : ((W.packet b D e).Y a) ≃ₜ Z := {
    toFun y := ⟨y.val.val,(W.in_fiber D e a.val y.val).mp y.prop⟩
    invFun z := ⟨W.intoSpace D e z,(W.in_fiber D e a.val _).mpr z.prop⟩
    left_inv _ := rfl
    right_inv _ := rfl
    continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  }
  exact k.isOpenEmbedding.stronglyLocallyContractibleSpace

end JSP1045.Prym.BranchSystem
#print axioms JSP1045.Prym.BranchSystem.packet
#print axioms JSP1045.Prym.BranchSystem.fiber_slc
