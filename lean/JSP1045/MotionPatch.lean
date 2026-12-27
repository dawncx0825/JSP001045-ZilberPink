import OAI.AlgebraicGeometry.ZilberPink.AG.EtaleExist
import OAI.AlgebraicGeometry.ZilberPink.AG.EtaleOpen
import OAI.AlgebraicGeometry.ZilberPink.AG.SmoothAn
import OAI.AlgebraicGeometry.ZilberPink.AG.MoreImm

/-! A smooth coordinate patch on the Zariski closure of a holomorphic germ. -/
noncomputable section
namespace JSP1045
open AlgebraicGeometry Set Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.AG

variable {Y : Type} [Var Y] {S : Set Y}

attribute [local instance high] zar in
private theorem open_inter_range {X : Type} [Var X] {i : X → Y} (hi : Imm i)
    {W : Set X} (hw : ZO W) : ∃ V : Set Y, ZO V ∧ i '' W = V ∩ range i :=
  hi.zIsEmbedding.isInducing.image_eq_isOpen_inter_range hw

/-- A nonempty open part of an irreducible closed subvariety admits a
single étale coordinate system, of size equal to its dimension. -/
theorem motion_patch (hi : ZI S) (hc : ZC S) :
    ∃ X : Type, ∃ _ : Var X, ∃ n : ℕ, ∃ (j : X → Y) (z : X → Fin n → ℂ),
      Imm j ∧ Smooth (model X).π ∧ ZI (univ : Set X) ∧ (∀ x, EtaleCoord z x) ∧
      n = dimZ S ∧ ∃ V : Set Y, ZO V ∧ (S ∩ V).Nonempty ∧ range j = S ∩ V := by
  have : Fact (ZLC S) := ⟨hc.zlc⟩
  have := hi.nonempty.to_subtype
  have hs : ZI (univ : Set S) := zi_univ_subtype.mpr hi
  obtain ⟨a,ha⟩ := (dense_smoothPt (X := S)).nonempty
  obtain ⟨n,z,hz⟩ := SmoothPt.exists_etaleCoord ha
  let W := {b : S | EtaleCoord z b}
  have hw : ZO W := zo_etaleCoord
  have : Fact (ZLC W) := ⟨hw.zlc⟩
  let j : W → Y := fun b => b.val.val
  have hj : Imm j := imm_val.comp imm_val
  have sm : Smooth (model W).π := hw.smooth_iff.mpr (fun _ hb => EtaleCoord.smoothPt hb)
  have iw : ZI (univ : Set W) := by
    apply zi_univ_subtype.mpr
    simpa only [univ_inter] using hs.inter hw ⟨a,mem_univ _,hz⟩
  refine ⟨W,inferInstance,n,j,W.domRestrict z,hj,sm,iw,
    fun b => hw.etaleCoord_iff.mpr b.property,?_,?_⟩
  · have hd := hz.smoothPt.hasDim hs
    rw [dimZ_subtype] at hd
    exact (pureDim_cn n (z a)).unique (hz.holIsoAt.hasDim_iff.mp hd)
  · have i : Imm (Subtype.val : S → Y) := imm_val
    obtain ⟨V,hV,he⟩ := open_inter_range i hw
    rw [Subtype.range_val,inter_comm] at he
    refine ⟨V,hV,he ▸ ⟨a.val,a,hz,rfl⟩,?_⟩
    change range ((Subtype.val : S → Y) ∘ (Subtype.val : W → S)) = _
    rw [range_comp,Subtype.range_val,he]

variable {X : Type} [Var X] {E : Type*} [TopologicalSpace E] [Plots E]
  {j : X → Y} {p : E → Y} {x : E}

/-- A holomorphic germ in an immersed subvariety lifts holomorphically. -/
theorem motion_lift (hj : Imm j) (hp : HolAt p x)
    (hr : ∀ᶠ y in 𝓝 x, p y ∈ range j) :
    ∃ q : E → X, HolAt q x ∧ ∀ᶠ y in 𝓝 x, j (q y) = p y := by
  obtain ⟨a,_⟩ := hr.self_of_nhds
  have : Nonempty X := ⟨a⟩
  let q := Function.invFun j ∘ p
  have he : (fun y => j (q y)) =ᶠ[𝓝 x] p := hr.mono fun _ hy => Function.invFun_eq hy
  exact ⟨q,hj.regAt_comp_iff.mp (hp.congr he.symm),he⟩

omit [Plots E] in
/-- Density on every neighborhood passes to any local lift. Only the lower
bound on the image closure is needed, so values outside the germ are irrelevant. -/
theorem motion_dense (hj : Imm j) {q : E → X} (he : ∀ᶠ y in 𝓝 x, j (q y) = p y)
    (hs : range j ⊆ S) (hd : ∀ U ∈ 𝓝 x, S ⊆ zcl (p '' U)) :
    ∀ U ∈ 𝓝 x, zcl (q '' U) = univ := by
  intro U hU
  rw [← hj.preimage_zcl_image]
  apply eq_univ_of_forall
  intro b
  apply zcl_mono (s := p '' (U ∩ {y | j (q y) = p y})) _ (hd _ (inter_mem hU he) (hs (mem_range_self b)))
  rintro _ ⟨y,⟨hy,h⟩,rfl⟩
  exact ⟨q y,mem_image_of_mem q hy,h⟩

theorem motion_lift_dense (hj : Imm j) (hp : HolAt p x) (hr : ∀ᶠ y in 𝓝 x, p y ∈ range j)
    (hs : range j ⊆ S) (hd : ∀ U ∈ 𝓝 x, zcl (p '' U) = S) :
    ∃ q : E → X, HolAt q x ∧ (∀ᶠ y in 𝓝 x, j (q y) = p y) ∧
      ∀ U ∈ 𝓝 x, zcl (q '' U) = univ := by
  obtain ⟨q,hq,he⟩ := motion_lift hj hp hr
  exact ⟨q,hq,he,motion_dense hj he hs (fun U hU => (hd U hU).symm.subset)⟩

/-- It suffices to know the image closure on open neighborhoods contained
in the chosen domain of the germ. -/
theorem motion_lift_dense_on (hj : Imm j) (hp : HolAt p x) (hr : ∀ᶠ y in 𝓝 x, p y ∈ range j)
    (hs : range j ⊆ S) {D : Set E} (hD : D ∈ 𝓝 x)
    (hd : ∀ U ⊆ D, IsOpen U → x ∈ U → zcl (p '' U) = S) :
    ∃ q : E → X, HolAt q x ∧ (∀ᶠ y in 𝓝 x, j (q y) = p y) ∧
      ∀ U ∈ 𝓝 x, zcl (q '' U) = univ := by
  obtain ⟨q,hq,he⟩ := motion_lift hj hp hr
  refine ⟨q,hq,he,motion_dense hj he hs ?_⟩
  intro U hU
  obtain ⟨V,hV,ho,hx⟩ := mem_nhds_iff.mp (inter_mem hU hD)
  rw [← hd V (hV.trans inter_subset_right) ho hx]
  exact zcl_mono (image_mono (hV.trans inter_subset_left))

#print axioms motion_lift_dense_on
#print axioms motion_patch
#print axioms motion_lift_dense
end JSP1045
