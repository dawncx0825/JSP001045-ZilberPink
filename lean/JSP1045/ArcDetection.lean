import JSP1045.PathSeparation
import OAI.Analysis.Nash.AlgebraicBranch

/-! Finite detection on the fibers and semialgebraicity of the locus of
successful choices of tests, descended through the marking cover. -/
noncomputable section
namespace JSP1045.PanelGrowth

open AlgebraicGeometry CategoryTheory Matrix Module Set Opposite _root_.Topology Filter
open OAI.NumberTheory.Transcendence Geo Cell
open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
open OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies
open OAI.AlgebraicGeometry.ZilberPink.Coefficients
open OAI.AlgebraicGeometry.ZilberPink.PurePeriod
open OAI.AlgebraicGeometry.ZilberPink.Jacobi.GrowthData

lemma detect_subfamily {T V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Nonempty T] (f : T → Module.Dual ℂ V)
    (h : ∀ v : V, v ≠ 0 → ∃ i, f i v ≠ 0) {m : ℕ} (hm : finrank ℂ V ≤ m) :
    ∃ a : Fin m → T, Function.Injective (fun v i => f (a i) v) := by
  classical
  obtain ⟨κ,b,_,hb,li⟩ := exists_linearIndependent' ℂ f
  have := li.finite
  let := Fintype.ofFinite κ
  have hc : Fintype.card κ ≤ Fintype.card (Fin m) := by
    rw [Fintype.card_fin]
    exact li.fintype_card_le_finrank.trans (by rw [Subspace.dual_finrank_eq]; exact hm)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  let a := Function.extend e b (fun _ => Classical.ofNonempty)
  refine ⟨a,fun v w hv => ?_⟩
  by_contra n
  obtain ⟨i,hi⟩ := h (v-w) (sub_ne_zero.mpr n)
  apply hi
  have f0 : f i ∈ Submodule.span ℂ (range (f ∘ b)) := by
    rw [hb]
    exact Submodule.subset_span (mem_range_self i)
  generalize f i = fi at f0 ⊢
  induction f0 using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨j,rfl⟩ := hu
    have q := congrFun hv (e j)
    simp only [a,e.injective.extend_apply] at q
    exact (map_sub _ _ _).trans (sub_eq_zero.mpr q)
  | zero => rfl
  | add x y _ _ hx hy => rw [LinearMap.add_apply,hx,hy,add_zero]
  | smul c x _ hx => rw [LinearMap.smul_apply,hx,smul_zero]

variable {H : Hall} {A : Type} [SACoord A] [TopologicalSpace A] [SASpace univ A]
    {m : ℕ} {n : Type} [Fintype n]

theorem good_choice {V : Set (H.Pt × A)} (vo : IsOpen V)
    (vs : SA univ (fun z => z ∈ V)) (ok : V → Prop)
    (L : (Prod.map H.loc (id : A → A) ⁻¹' V) → Matrix (Fin m) n ℂ)
    (cl : Continuous L) (rat : ∀ x i j, ∃ v : ℚ, L x i j = v)
    (test : ∀ z, ok (V.restrictPreimage (Prod.map H.loc (id : A → A)) z) ↔
      Function.Injective (L z).mulVec) :
    IsOpen (Subtype.val '' {z | ok z} : Set (H.Pt × A)) ∧
    SA univ (fun z => z ∈ (Subtype.val '' {z | ok z} : Set (H.Pt × A))) := by
  let g := Prod.map H.loc (id : A → A)
  have cg : Continuous g := H.loc.continuous.prodMap continuous_id
  have go : IsOpenMap g := H.covering.isLocalHomeomorph.isOpenMap.prodMap IsOpenMap.id
  have gs : Function.Surjective g := H.surjective.prodMap Function.surjective_id
  have : SA.QE := @Effective.DNF.assemblyStepQE Effective.EffQE.assemblyStep
  have := SATopology.assemblyStep
  have : LocallyConnectedSpace A := by
    apply locallyConnectedSpace_iff_subsets_isOpen_isConnected.mpr
    intro x U hU
    obtain ⟨W,hx,hs,ho,_,hc⟩ := SA.contractible_basis univ hU
    have := hc.space
    exact ⟨W,hs,ho,hx,⟨⟨x,hx⟩,isPreconnected_iff_preconnectedSpace.mpr inferInstance⟩⟩
  have := (vo.preimage cg).locallyConnectedSpace
  have hl : IsLocallyConstant L := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    filter_upwards [isOpen_connectedComponent.mem_nhds (mem_connectedComponent (x := x))] with y hy
    ext i j
    let f := fun z => L z i j
    have c : Continuous f := by unfold f; fun_prop
    have hs : f '' connectedComponent x ⊆ range (Rat.cast : ℚ → ℂ) := by
      rintro _ ⟨z,_,rfl⟩
      obtain ⟨v,hv⟩ := rat z i j
      exact ⟨v,hv.symm⟩
    have ss := (countable_range _).isTotallyDisconnected _ hs
      (isPreconnected_connectedComponent.image f c.continuousOn)
    exact ss ⟨y,hy,rfl⟩ ⟨x,mem_connectedComponent,rfl⟩
  have hk : IsLocallyConstant ok := by
    have he : ok ∘ V.restrictPreimage g = (fun M => Function.Injective M.mulVec) ∘ L :=
      funext fun z => propext (test z)
    intro U
    have o := (go.restrictPreimage V) _ (show IsOpen ((ok ∘ V.restrictPreimage g) ⁻¹' U) by
      rw [he]; exact hl.comp _ U)
    rw [Set.preimage_comp, Set.image_preimage_eq _ (V.restrictPreimage_surjective gs)] at o
    exact o
  have h : IsClopen {z | ok z} := by simpa using hk.isClopen_fiber True
  have : SASpace univ H.Pt := SASpace.of_embedding (bar_sa H) (bar_emb H).isEmbedding
  have := SASpace.subtype vs
  have sa := OAI.Analysis.Nash.semialgebraic_of_isClopen univ h
  refine ⟨vo.isOpenMap_subtype_val _ h.2,?_⟩
  have := SASpace.subtype sa
  have t : SA univ (fun z : {z | ok z} => z.val.val) := SA.self.val.val
  exact t.range.congr' fun z => by
    constructor
    · rintro ⟨x,rfl⟩; exact ⟨x.val,x.prop,rfl⟩
    · rintro ⟨x,hx,rfl⟩; exact ⟨⟨x,hx⟩,rfl⟩

end JSP1045.PanelGrowth
#print axioms JSP1045.PanelGrowth.good_choice
#print axioms JSP1045.PanelGrowth.detect_subfamily
