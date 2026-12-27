import JSP1045.PinkPolarVertical
import OAI.AlgebraicGeometry.ZilberPink.Pink.TransporterBounds

/-! Compact representatives over compact sets of actual (unquotiented)
mixed coordinates. The finite multiplicity of the Hodge map is retained. -/
noncomputable section
namespace JSP1045.PinkBridge
open OAI.AlgebraicGeometry.ZilberPink Pink Pink.PointedDomain
open OAI.NumberTheory.Transcendence Groups Matrix QGrp Hodge Analytic
open Filter Set Topology
open scoped RealApproximation Matrix.Norms.Operator Pointwise PointedDomain
attribute [local instance 100] LieRing.ofAssociativeRing

variable {m n : PointedDomain} {q : m.Hom n}

private lemma lift_compact_pure (hq : q.φ.RQ) {S : Set n.dom} (hs : IsCompact S) :
    ∃ C : Set m.P, IsCompact C ∧ ∀ y ∈ S, ∃ g ∈ C, g ∈ m.moves ∧
      q.onDom (m.act g m.pt) = y := by
  choose B k b using fun x : m.dom => m.compact_near x
  have cov : S ⊆ ⋃ x : m.dom, interior (q.onDom '' B x) := by
    intro y _
    obtain ⟨x,rfl⟩ := q.surj hq.1 y
    obtain ⟨s,e,h,t⟩ := q.local_section hq.1 x
    apply mem_iUnion.mpr
    refine ⟨x,mem_interior_iff_mem_nhds.mpr ?_⟩
    have hs := h.continuousAt.tendsto
    rw [e] at hs
    filter_upwards [hs.eventually (b x),t] with z hz ez
    exact ⟨s z,hz,ez⟩
  obtain ⟨T,hT⟩ := hs.elim_finite_subcover _ (fun _ => isOpen_interior) cov
  obtain ⟨C,hC,a⟩ := m.spring_lift m.pt (T.isCompact_biUnion fun x _ => k x)
  refine ⟨C,hC,fun y hy => ?_⟩
  obtain ⟨x,hx,u⟩ := mem_iUnion₂.mp (hT hy)
  obtain ⟨z,hz,rfl⟩ := interior_subset u
  obtain ⟨g,hg,hgc,rfl⟩ := a z (mem_iUnion₂.mpr ⟨x,hx,hz⟩)
  exact ⟨_,hgc,m.spring_moves hg,rfl⟩

private lemma translate_finite (m : PointedDomain) {C : Set m.P} (hc : IsCompact C) :
    ∃ L : Set m.dom, IsCompact L ∧ ∀ g ∈ C, g ∈ m.moves →
      ∀ x : m.dom, m.h (m.act g m.pt) = m.h x → x ∈ L := by
  have := m.continuous_act
  have k : IsCompact (Subtype.val ⁻¹' C : Set m.moves) :=
    m.closed_moves.isClosedEmbedding_subtypeVal.isCompact_preimage hc
  let S := {x : m.dom | m.h x = m.h m.pt}
  have s : S.Finite := (m.D.finite (m.h m.pt)).preimage
    (Subtype.val_injective (p := fun x => x ∈ connectedComponent m.p)).injOn
  refine ⟨_,(k.prod s.isCompact).image (continuous_fst.smul continuous_snd),?_⟩
  intro g hg gm x e
  refine ⟨(⟨g,gm⟩,m.act g⁻¹ x),⟨hg,?_⟩,act_act_inv gm x⟩
  apply Hodge.ext_fun
  intro t
  rw [h_act (inv_mem gm),← e,h_act gm]
  group

namespace PolarOrigin
variable (O : PolarOrigin m) (p : Middle m)

private lemma adj_compact {C : Set m.P} (hC : IsCompact C) :
    ∃ T : Set m.P.lie, IsCompact T ∧
      ∀ g ∈ C, g ∈ m.moves → O.T (m.act g m.pt) ∈ T := by
  have c : Continuous (fun g => m.P.ad g (O.T m.pt)) := by
    apply continuous_induced_rng.mpr
    change Continuous (fun g => (m.P.ad g (O.T m.pt)).val)
    simp only [QGrp.ad_val]
    exact (m.P.continuous_mat.mul continuous_const).mul (m.P.continuous_mat.comp continuous_inv)
  exact ⟨_,hC.image c,fun g hg gm => ⟨g,hg,(O.move_T gm _).symm⟩⟩

private lemma bounded_T {W : Set p.V} (hw : IsCompact W) {C : Set m.P.Mat} (hc : IsCompact C) :
    ∃ T : Set m.P.lie, IsCompact T ∧
      ∀ x, O.middle p x ∈ W → O.center x ∈ C → O.T x ∈ T := by
  let L := (PolarFamily.embed (p := p) O.θ).comp m.P.unipRad.skin.subtype
  have inj : Function.Injective L := by
    intro X Y e
    exact Subtype.ext (PolarFamily.embed_inj (p := p) O.euler X.property Y.property e)
  obtain ⟨a,ha⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  let b := m.P.unipRad.skin.subtype.comp a
  refine ⟨_,(hw.prod hc).image (b.continuous_of_finiteDimensional.add
    (continuous_const (y := O.θ))),?_⟩
  intro x hx cx
  let v : m.P.unipRad.skin := ⟨O.t x,O.gap x⟩
  refine ⟨L v,⟨hx,cx⟩,?_⟩
  change (a (L v)).val + O.θ = _
  have u : a (L v) = v := DFunLike.congr_fun ha v
  rw [u]
  exact sub_add_cancel _ _

private lemma real_translation (x z : m.dom) :
    m.P.ex (p.lift (O.middle p x - O.middle p z)) ∈ m.moves := by
  apply m.steam.ex
  apply m.D.stain.clear_le
  change m.P.lieGal cc _ = _
  rw [← p.lift_gal,twist_sub,O.middle_real p x cc MixedTate.Jets.fixes_cc,O.middle_real p z cc MixedTate.Jets.fixes_cc]
  rfl

private lemma translate_middle (hq : q.φ.RQ) {S : Set n.dom} (hs : IsCompact S)
    {W : Set p.V} (hw : IsCompact W) :
    ∃ C : Set m.P, IsCompact C ∧ ∀ x, q.onDom x ∈ S → O.middle p x ∈ W →
      ∃ g ∈ C, g ∈ m.moves ∧ q.onDom (m.act g m.pt) = q.onDom x ∧
        O.middle p (m.act g m.pt) = O.middle p x := by
  obtain ⟨C,hC,l⟩ := lift_compact_pure hq hs
  obtain ⟨T,k,t⟩ := O.adj_compact hC
  let f := fun Y => p.π (Y - O.θ)
  have cf : Continuous f := p.π.continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const)
  have cm := ((hw.prod (k.image cf)).image (continuous_fst.sub continuous_snd)).image (m.P.continuous_ex.comp p.lift.continuous_of_finiteDimensional)
  refine ⟨_,cm.mul hC,fun x hx b => ?_⟩
  obtain ⟨g,hg,gm,eq⟩ := l _ hx
  let z := m.act g m.pt
  let X := p.lift (O.middle p x - O.middle p z)
  have hn : m.P.ex X ∈ m.moves := O.real_translation p x z
  refine ⟨m.P.ex X * g,⟨_,⟨_,⟨(_, _),⟨b,_,t _ hg gm,rfl⟩,rfl⟩,rfl⟩,_,hg,rfl⟩,mul_mem hn gm,?_⟩
  change q.onDom (m.act (m.P.ex X * g) m.pt) = _ ∧ O.middle _ (m.act (m.P.ex X * g) m.pt) = _
  rw [act_mul hn gm,vertical_pure hq _ (p.mem _) hn,
    O.vertical_middle_shift p _ (p.mem _) hn,p.π_lift]
  exact ⟨eq,add_sub_cancel ..⟩

theorem coordinates_compact (hq : q.φ.RQ) {S : Set n.dom} (hs : IsCompact S)
    {W : Set p.V} (hw : IsCompact W) {C : Set m.P.Mat} (hc : IsCompact C) :
    ∃ L : Set m.dom, IsCompact L ∧ ∀ x, q.onDom x ∈ S → O.middle p x ∈ W →
      O.center x ∈ C → x ∈ L := by
  obtain ⟨T,k,t⟩ := O.bounded_T p hw hc
  obtain ⟨B,d,a⟩ := O.translate_middle p hq hs hw
  obtain ⟨U,u,e⟩ := O.adj_compact d
  have c : Continuous (fun X : m.P.lie => m.P.ex ((2⁻¹ : ℂ) • X)) :=
    m.P.continuous_ex.comp (continuous_const_smul (2⁻¹ : ℂ))
  obtain ⟨L,l,b⟩ := translate_finite m ((((k.prod u).image (continuous_fst.sub continuous_snd)).image c).mul d)
  refine ⟨L,l,fun x hx h j => ?_⟩
  obtain ⟨g,hg,gm,qg,mg⟩ := a _ hx h
  let z := m.act g m.pt
  let X := (2⁻¹ : ℂ) • (O.T x - O.T z)
  have xu : X ∈ m.D.stain.skin := by
    apply Submodule.smul_mem
    have w := sub_mem (O.gap x) (O.gap z)
    rw [sub_sub_sub_cancel_right] at w
    apply (p.ker w).mp
    rw [map_sub,sub_eq_zero]
    simpa only [middle,PolarOrigin.t,map_sub,sub_left_inj] using mg.symm
  have xm : m.P.ex X ∈ m.moves := m.steam.ex (m.D.stain.steamL_skin xu)
  have gx : m.P.ex X * g ∈ ((fun Y => m.P.ex ((2⁻¹ : ℂ) • Y)) '' ((fun p : m.P.lie × m.P.lie => p.1 - p.2) '' (T ×ˢ U))) * B :=
    ⟨_,⟨_,⟨(_,_),⟨t _ h j,e _ hg gm⟩,rfl⟩,rfl⟩,_,hg,rfl⟩
  apply b _ gx (mul_mem xm gm)
  rw [act_mul xm gm]
  have te : O.T (m.act (m.P.ex X) z) = O.T x := by
    rw [O.vertical_center_T _ xu xm,← two_smul ℂ X]
    dsimp only [X]
    rw [smul_smul,mul_inv_cancel₀ (by norm_num : (2:ℂ) ≠ 0),one_smul,add_sub_cancel]
  apply O.separates p hq
  · have qz : q.onDom (m.act (m.P.ex X) z) = q.onDom x :=
      (vertical_pure hq z (QSub.skin_mono m.D.drop.le xu) xm).trans qg
    exact Hodge.ext_fun fun s => ((q.hue _ s).symm.trans
      ((congrArg (fun y => n.h y s) qz).trans (q.hue _ s)))
  · change p.π (O.T (m.act (m.P.ex X) z) - O.θ) = _
    rw [te]; rfl
  · change (depth O.θ (O.T (m.act (m.P.ex X) z) - O.θ)).val = _
    rw [te]; rfl

end PolarOrigin
#print axioms PolarOrigin.coordinates_compact
end JSP1045.PinkBridge
