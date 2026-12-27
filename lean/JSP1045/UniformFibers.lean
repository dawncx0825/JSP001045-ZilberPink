module
public import JSP1045.RelativeTri

/-! Simultaneous embeddings in a fixed cube whose distinguished image
sets vary in a finite family. -/
@[expose] public noncomputable section
namespace JSP1045.PanelGrowth

open Set Topology
open scoped unitInterval
open OAI.NumberTheory.Transcendence.Geo Cut

variable {T X : Type} [SACoord T] [SACoord X] [TopologicalSpace X]
    [SASpace univ X] {B : Type}

private lemma range_finite {R Y ι : Type} [Finite ι]
    {f : R → Y → ι → I} {s : R → Set Y}
    (h : ∀ r, (∃ K, range (f r) = realization K) ∧ Detect (f r) (· ∈ s r)) :
    (range (fun r => f r '' s r)).Finite := by
  let F (k : Set (Set ι) × Set (Set ι)) :=
    realization k.1 ∩ {x | support x ∈ k.2}
  refine (finite_range F).subset ?_
  rintro _ ⟨r,rfl⟩
  obtain ⟨⟨K,hK⟩,det⟩ := h r
  refine ⟨(K,(support ∘ f r) '' s r),?_⟩
  change realization K ∩ {x | support x ∈ (support ∘ f r) '' s r} = _
  rw [← hK]
  ext z
  constructor
  · rintro ⟨⟨x,rfl⟩,y,hy,e⟩
    exact ⟨x,(det e).mp hy,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨⟨x,rfl⟩,x,hx,rfl⟩

theorem uniform_fibers [Finite B] (s : B → T → Set X)
    (hs : ∀ b, SA univ (fun z : T × X => z.2 ∈ s b z.1)) :
    ∃ (ι : Type) (_ : Finite ι) (f : T × X → ι → I), SA univ f ∧
      (∀ t, IsEmbedding (fun x => f (t,x))) ∧
      ∀ b, (range (fun t => (fun x => f (t,x)) '' s b t)).Finite := by
  obtain ⟨n,e,ee,he⟩ := into_cube (X := X) univ
  let p (b : B) (z : T × (Fin n → I)) := z.2 ∈ e '' s b z.1
  have hp (b) : SA univ (p b) := by
    change SA univ (fun z : T × (Fin n → I) => ∃ x, x ∈ s b z.1 ∧ e x = z.2)
    apply SA.ex
    apply SA.and
    · exact (hs b).comp (show SA univ (fun z : (T × (Fin n → I)) × X => (z.1.1,z.2)) by sadef)
    · sadef
  obtain ⟨ι,_,g,sg,m⟩ := RelativeTri.cube n T p hp
  refine ⟨ι,inferInstance,fun z => g (z.1,e z.2),sg.comp (by sadef),
    fun t => (m t).1.emb.comp ee,fun b => ?_⟩
  have h : (range (fun t => (fun y => g (t,y)) '' (e '' s b t))).Finite :=
    range_finite (f := fun t y => g (t,y)) (s := fun t => e '' s b t)
      (fun t => ⟨(m t).1.realized,(m t).2 b⟩)
  simpa only [image_image] using h

theorem finite_patterns [Finite B] (s : B → T → Set X)
    (hs : ∀ b, SA univ (fun z : T × X => z.2 ∈ s b z.1)) :
    ∃ (ι : Type) (_ : Finite ι) (f : T × X → ι → I), SA univ f ∧
      (∀ t, IsEmbedding (fun x => f (t,x))) ∧
      (range (fun t b => (fun x => f (t,x)) '' s b t)).Finite ∧
      ∀ u, SA univ (fun t => ∀ b,
        (fun x => f (t,x)) '' s b t = (fun x => f (u,x)) '' s b u) := by
  obtain ⟨ι,_,f,sf,hf,h⟩ := uniform_fibers s hs
  refine ⟨ι,inferInstance,f,sf,hf,?_,fun u => ?_⟩
  · exact (Set.Finite.pi' (fun b => h b)).subset (by rintro _ ⟨t,rfl⟩ b; exact ⟨t,rfl⟩)
  · apply SA.forall_finite
    intro b
    have g : SA univ (fun z : T × (ι → I) => z.2 ∈ (fun x => f (z.1,x)) '' s b z.1) := by
      change SA univ (fun z : T × (ι → I) => ∃ x, x ∈ s b z.1 ∧ f (z.1,x) = z.2)
      apply SA.ex
      apply SA.and
      · exact (hs b).comp (show SA univ (fun z : (T × (ι → I)) × X => (z.1.1,z.2)) by sadef)
      · sadef
    simp only [Set.ext_iff]
    exact SA.all (g.iff (g.comp (show SA univ (fun z : T × (ι → I) => (u,z.2)) by sadef)))

end JSP1045.PanelGrowth
#print axioms JSP1045.PanelGrowth.finite_patterns
