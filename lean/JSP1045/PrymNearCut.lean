import JSP1045.PrymNearCentral

/-! A closed cut is allowed provided that the cutoff can be preserved
by motion along the base at every surviving smooth point. -/
noncomputable section
namespace JSP1045.Prym.Near
open Set Function Filter Topology
open OAI.NumberTheory.Transcendence Betti MumfordTate.M Milnor
open scoped unitInterval

variable {X : Type} [TopologicalSpace X] {p : C(X,ℂ)} {N A : Set X}

lemma canMove_cut {x : A} (h : CanMove p A x.val) :
    CanMove (p.comp (subVal A)) ∅ x := by
  classical
  obtain ⟨g,hg⟩ := CanMove.iff_exists.mp h
  let j : A × ℂ → X × ℂ := fun z => (z.1.val,z.2)
  have cj : Continuous j := by unfold j; fun_prop
  let f : A × ℂ → A := fun z => if a : g (j z) ∈ A then ⟨_,a⟩ else x
  have H : ∀ᶠ z in 𝓝 (x,p x.val), ContinuousAt g (j z) ∧ p (g (j z)) = z.2 ∧
      (z.2 = p z.1.val → g (j z) = z.1.val) ∧ (f z).val = g (j z) := by
    filter_upwards [(cj.tendsto (x,p x.val)).eventually hg] with z hz
    exact ⟨hz.1,hz.2.1,hz.2.2.2,by simp only [f,dif_pos (hz.2.2.1.mpr z.1.prop)]⟩
  apply CanMove.iff_exists.mpr
  refine ⟨f,?_⟩
  filter_upwards [H,eventually_eventually_nhds.mpr H] with z h h'
  refine ⟨?_,(congrArg p h.2.2.2).trans h.2.1,Iff.rfl,fun e => Subtype.ext (h.2.2.2.trans (h.2.2.1 e))⟩
  apply IsEmbedding.subtypeVal.isInducing.continuousAt_iff.mpr
  exact (h.1.comp cj.continuousAt).congr (Filter.EventuallyEq.symm (h'.mono fun _ w => w.2.2.2))

lemma HasBall.cut {x : A} (h : HasBall p x.val) (a : A ∈ 𝓝 x.val) :
    HasBall (p.comp (subVal A)) x := by
  intro U hu
  obtain ⟨V,hv,v⟩ := (mem_nhds_subtype ..).mp hu
  obtain ⟨r,hr,j,ej,z,b,sq⟩ := h _ (inter_mem a hv)
  let g : C(Ball 2 r,A) := ⟨fun w => ⟨j w,(b (mem_range_self w)).1⟩,j.continuous.subtype_mk _⟩
  have e : IsEmbedding g := (IsEmbedding.of_comp_iff .subtypeVal).mp ej.isEmbedding
  have rge : range g = (subVal A) ⁻¹' range j := by
    ext y
    exact ⟨fun ⟨w,hw⟩ => ⟨w,congrArg Subtype.val hw⟩,fun ⟨w,hw⟩ => ⟨w,Subtype.ext hw⟩⟩
  refine ⟨r,hr,g,⟨e,rge.symm ▸ ej.isOpen_range.preimage (subVal A).continuous⟩,Subtype.ext z,?_,sq⟩
  rintro _ ⟨w,rfl⟩
  exact v (b (mem_range_self w)).2

lemma Nodal.cut (h : Nodal p N) (a : IsClosed A)
    (mov : ∀ x ∈ A, p x = 0 → x ∉ N → CanMove p A x)
    (nodes : ∀ x ∈ A, x ∈ N → A ∈ 𝓝 x) :
    Nodal (p.comp (subVal A)) (subVal A ⁻¹' N) :=
  ⟨h.proper.comp a.isProperMap_subtypeVal,h.finite.preimage Subtype.val_injective.injOn,
    fun x e n => canMove_cut (mov x x.prop e n),
    fun x m => (h.node x m).cut (nodes x x.prop m)⟩

lemma Nodal.closed_tube (h : Nodal p N) {D : Set ℂ} (hd : D ∈ 𝓝 0) (cl : IsClosed D) :
    Nodal (p.comp (subVal (tube p D))) (subVal (tube p D) ⁻¹' N) := by
  apply h.cut (cl.preimage p.continuous)
  · intro x _ e n
    apply (h.move x e n).compl.congr (f' := p) .rfl
    have t : tube p D ∈ 𝓝 x := p.continuous.continuousAt (e.symm ▸ hd)
    filter_upwards [t] with y hy
    exact iff_of_true (by simp) hy
  · intro x _ m
    exact p.continuous.continuousAt ((h.node x m).zero.symm ▸ hd)

end JSP1045.Prym.Near
#print axioms JSP1045.Prym.Near.Nodal.closed_tube
