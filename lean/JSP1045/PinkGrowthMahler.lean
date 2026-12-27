import OAI.AlgebraicGeometry.ZilberPink.Pink.Mahler
import JSP1045.PinkPureAction

/-! Thick compactness for any faithful rational representation. Mahler first
reduces by integral matrices. The commutator tensor argument reduces these
choices to finitely many cosets of the rational image. -/
noncomputable section
namespace JSP1045.PinkGrowth
open Set Matrix OAI.AlgebraicGeometry.ZilberPink.Pink
open OAI.NumberTheory.Transcendence Groups QGrp
attribute [local instance 100] LieRing.ofAssociativeRing

lemma finite_cover_vle {G X : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {H L : Subgroup G} (v : VLe H L) (a : X → G)
    {K : Set G} (c : IsCompact K) (t : ∀ x, ∃ g ∈ H, g * a x ∈ K) :
    ∃ C : Set G, IsCompact C ∧ ∀ x, ∃ u ∈ L, u * a x ∈ C := by
  have := v.finite
  let R := H ⧸ L.subgroupOf H
  let T : R → G := fun q => q.out.val⁻¹
  refine ⟨_,((Set.finite_range T).isCompact.prod c).image
    (continuous_fst.mul continuous_snd),fun x => ?_⟩
  obtain ⟨g,hg,e⟩ := t x
  let q : R := (⟨g,hg⟩ : H)
  have hl : q.out.val⁻¹ * g ∈ L :=
    show q.out⁻¹ * ⟨g,hg⟩ ∈ L.subgroupOf H from QuotientGroup.eq.mp q.out_eq
  exact ⟨_,hl,⟨T q,g * a x⟩,⟨Set.mem_range_self _,e⟩,(mul_assoc ..).symm⟩

variable {G H : QGrp} {X : Type}

lemma finite_cover_image (a : G.AdjointReductive) (f : G.Hom H)
    (i : Function.Injective f) (v : X → G) {L : Subgroup G} (l : VLe (G.pts ℤ) L)
    (m : X → H) (hm : ∀ x, m x ∈ H.pts ℤ) {K : Set H} (k : IsCompact K)
    (hk : ∀ x, m x * f (v x) ∈ K) :
    ∃ C : Set G, IsCompact C ∧ ∀ x, ∃ u ∈ L, u * v x ∈ C := by
  obtain ⟨b,_,hb⟩ := f.toIm.inverse
    ⟨fun _ _ e => i (congrArg f.im.inc e),f.surj_toIm⟩
  have vl : VLe ((f.im.group.pts ℤ).map b.hom) L :=
    (vle_map_integral f.im.group.rational b.regular b.rationalOn_rep).trans l

  let q : X → H ⧸ f.im.inside := fun x => m x
  have hq := f.im.finite_mod m hm k (fun x => ⟨_,a.perfect_im f (v x),hk x⟩)
    q (fun _ _ => QuotientGroup.eq.mpr)
  have := hq.to_subtype
  let r (z : range q) := m z.property.choose
  have c := (((Set.finite_range r).isCompact.image continuous_inv).prod k).image
    (continuous_fst.mul continuous_snd)
  refine finite_cover_vle vl v ((f.closedEmbedding i).isCompact_preimage c) (fun x => ?_)
  let z : range q := ⟨q x,x,rfl⟩
  have e : (r z)⁻¹ * m x ∈ f.im.inside := QuotientGroup.eq.mp z.property.choose_spec
  let d : f.im.group := ⟨_,e⟩
  have hd : d ∈ f.im.group.pts ℤ :=
    show (r z)⁻¹ * m x ∈ H.pts ℤ from mul_mem (inv_mem (hm _)) (hm x)
  refine ⟨b d,⟨d,hd,rfl⟩,?_⟩
  rw [Set.mem_preimage,map_mul,← f.inc_toIm (b d),hb]
  exact ⟨⟨(r z)⁻¹,m x * f (v x)⟩,⟨⟨_,Set.mem_range_self z,rfl⟩,hk x⟩,(mul_assoc ..).symm⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem thick_cover (p : G.AdjointReductive) (f : G.Rep ι)
    (i : Function.Injective f) {ε : ℝ} (e : 0 < ε)
    (v : X → G.pts ℝ)
    (t : ∀ x, ∀ z : ι → ℤ, z ≠ 0 → ε ≤ ‖(f.rep (v x).val⁻¹).val *ᵥ (Int.cast ∘ z)‖) :
    ∃ C : Set G, IsCompact C ∧ ∀ x, ∃ u ∈ G.pts ℤ, u * (v x).val ∈ C := by
  obtain ⟨K,k,h⟩ := QGrp.mahler (n := ι) e
  choose m' hm hk using fun x =>
    h (f (v x).val⁻¹) (f.mem_pts (inv_mem (v x).property)) (p.det f _) (t x)
  have h' (x) : (m' x)⁻¹ * f (v x).val ∈ Inv.inv '' K := by
    exact ⟨_,hk x,by rw [_root_.mul_inv_rev,map_inv,inv_inv]⟩
  exact finite_cover_image p f i (fun x => (v x).val)
    (VLe.of_le le_rfl) (fun x => (m' x)⁻¹) (fun x => inv_mem (hm x))
    (k.image continuous_inv) h'

end JSP1045.PinkGrowth
#print axioms JSP1045.PinkGrowth.thick_cover
