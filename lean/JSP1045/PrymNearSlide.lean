import JSP1045.PrymNearNatural

/-! Transport through a continuous family over the closed unit interval.
Only relative motion on the cut is needed, and only the initial endpoint
requires the comparison with the entire path tube. -/
noncomputable section
namespace JSP1045.Prym.Near
open Set Function Filter Topology
open OAI.NumberTheory.Transcendence Betti MumfordTate.M
open scoped unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {p : C(X,ℂ)} {q : C(Y,ℂ)} {r : C(Z,ℂ)} {b : C(Z,I)} {ε : ℝ} {V : Set ℂ}

def Slides (r : C(Z,ℂ)) (b : C(Z,I)) (z : Z) : Prop :=
  ∃ g : Z × I → Z, ∀ᶠ y in 𝓝 (z,b z), ContinuousAt g y ∧ b (g y) = y.2 ∧
    r (g y) = r y.1 ∧ (y.2 = b y.1 → g y = y.1)

structure Motion (r : C(Z,ℂ)) (b : C(Z,I)) (V : Set ℂ) : Prop where
  compact : IsCompact (tube r V)
  move : ∀ z, r z ∈ V → Slides r b z

structure AtEnd (p : C(X,ℂ)) (r : C(Z,ℂ)) (b : C(Z,I)) (i : I) (f : C(X,Z)) : Prop where
  over : ∀ x, r (f x) = p x
  embedding : IsEmbedding f
  image : range f = b ⁻¹' {i}

variable {i : I} {f : C(X,Z)} {g : C(Y,Z)}

lemma AtEnd.on_image (a : AtEnd p r b i f) (U : Set ℂ) :
    range (onLevel (U := U) f a.over) = b.comp (subVal (tube r U)) ⁻¹' {i} := by
  ext z
  change _ ↔ z.val ∈ b ⁻¹' {i}
  rw [← a.image]
  constructor
  · rintro ⟨x,rfl⟩
    exact mem_range_self _
  rintro ⟨x,h⟩
  have hx : p x ∈ U := by rw [← a.over,h]; exact z.prop
  exact ⟨⟨x,hx⟩,Subtype.ext h⟩

private lemma canMove_stratum {A : Set X} {p : C(X,I)} {x : A} (h : CanMove p A x.val) :
    CanMove (p.comp (subVal A)) ∅ x := by
  classical
  obtain ⟨g,hg⟩ := CanMove.iff_exists.mp h
  let j : A × I → X × I := fun z => (z.1.val,z.2)
  have cj : Continuous j := by unfold j; fun_prop
  let f : A × I → A := fun z => if a : g (j z) ∈ A then ⟨_,a⟩ else x
  have H : ∀ᶠ z in 𝓝 (x,p x.val), ContinuousAt g (j z) ∧ p (g (j z)) = z.2 ∧
      (z.2 = p z.1.val → g (j z) = z.1.val) ∧ (f z).val = g (j z) := by
    filter_upwards [(cj.tendsto (x,p x.val)).eventually hg] with z hz
    exact ⟨hz.1,hz.2.1,hz.2.2.2,by simp only [f,dite_eq_left (hz.2.2.1.mpr z.1.prop)]⟩
  apply CanMove.iff_exists.mpr
  refine ⟨f,?_⟩
  filter_upwards [H,eventually_eventually_nhds.mpr H] with z h h'
  refine ⟨?_,(congrArg p h.2.2.2).trans h.2.1,Iff.rfl,fun e => Subtype.ext (h.2.2.2.trans (h.2.2.1 e))⟩
  apply IsEmbedding.subtypeVal.isInducing.continuousAt_iff.mpr
  exact (h.1.comp cj.continuousAt).congr (Filter.EventuallyEq.symm (h'.mono fun _ w => w.2.2.2))

lemma Motion.bijective [T2Space Z] (h : Motion r b V) (a : AtEnd p r b i f)
    {U : Set ℂ} (u : U ⊆ V) (cl : IsClosed U) :
    Bijective (pullH ℚ (onLevel (U := U) f a.over) 1) := by
  have : CompactSpace (tube r U) := isCompact_iff_compactSpace.mp
    (h.compact.of_isClosed_subset (cl.preimage r.continuous) (preimage_mono u))
  let B := b.comp (subVal (tube r U))
  have mov (z : tube r U) : CanMove B ∅ z := by
    apply canMove_stratum (p := b)
    obtain ⟨m,hm⟩ := h.move z.val (u z.prop)
    apply CanMove.iff_exists.mpr
    refine ⟨m,hm.mono fun w hw => ⟨hw.1,hw.2.1,?_,hw.2.2.2⟩⟩
    change r (m w) ∈ U ↔ r w.1 ∈ U
    rw [hw.2.2.1]
  have emb : IsEmbedding (onLevel (U := U) f a.over) :=
    (IsEmbedding.of_comp_iff .subtypeVal).mp (a.embedding.comp .subtypeVal)
  exact CanMove.bijective_pull_fiber ℚ B B.continuous.isProperMap
    (Support.ExhaustiblyCollapses.convex (convex_Icc (𝕜 := ℝ) 0 1) i)
    mov _ emb (a.on_image U) 1

theorem Specializes.slide [T2Space Z]
    {s : H p 0 →ₗ[ℚ] H p ε} {t : H q 0 →ₗ[ℚ] H q ε}
    (hs : Specializes p V ε s) (ht : Specializes q V ε t)
    (h : Motion r b V) (cl : IsClosed V)
    (a : AtEnd p r b i f) (e : ∀ y, r (g y) = q y)
    (x : H r 0) (w : H r ε)
    (eq : s (along f a.over 0 x) = along f a.over ε w) :
    t (along g e 0 x) = along g e ε w := by
  obtain ⟨v,hv⟩ := hs.all (along f a.over 0 x)
  obtain ⟨z,rfl⟩ := (h.bijective a Subset.rfl cl).2 v
  have z0 : restrict r V hs.zero z = x := by
    apply (h.bijective a (singleton_subset_iff.mpr hs.zero) isClosed_singleton).1
    change along f a.over 0 _ = along f a.over 0 _
    rw [along_restrict]
    exact hv
  have zt : restrict r V hs.mem z = w := by
    apply (h.bijective a (singleton_subset_iff.mpr hs.mem) isClosed_singleton).1
    change along f a.over ε _ = along f a.over ε _
    rw [along_restrict,← hs.factor,hv,eq]
  rw [← z0,← zt,along_restrict,along_restrict,ht.factor]

end JSP1045.Prym.Near
#print axioms JSP1045.Prym.Near.Specializes.slide
