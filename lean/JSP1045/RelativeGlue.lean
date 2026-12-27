module
public import JSP1045.RelativeModel

/-! Fiberwise models patch across any finite semialgebraic partition of
the parameter space. Padding by zeros does not create new nonempty cuts. -/
@[expose] public noncomputable section
namespace JSP1045.PanelGrowth.RelativeTri

open Set Topology
open scoped unitInterval
open OAI.NumberTheory.Transcendence.Geo Cut

variable {T X : Type} [SACoord T] [SACoord X] [TopologicalSpace X]
    [CompactSpace X] {B : Type} {A : Type}

def Models (p : B → T × X → Prop) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (f : T × X → ι → I), SA univ f ∧
    ∀ t, Model univ (fun x => f (t,x)) ∧ ∀ b, Detect (fun x => f (t,x)) (fun x => p b (t,x))

variable {ι : A → Type}

open scoped Classical in
def pad (a : A) (x : ι a → I) (i : Sigma ι) : I :=
  if h : i.1 = a then x (h ▸ i.2) else 0

@[simp] lemma pad_apply (a : A) (x : ι a → I) (i : ι a) :
    pad a x ⟨a,i⟩ = x i := by simp [pad]

@[fun_prop] lemma continuous_pad (a : A) : Continuous (pad (ι := ι) a) := by
  apply continuous_pi
  intro i
  unfold pad
  split <;> fun_prop

@[sadef] lemma sa_pad (a : A) : SA univ (pad (ι := ι) a) := by
  apply SA.pi
  intro i
  unfold pad
  split <;> sadef

lemma pad_model {a : A} {f : X → ι a → I} (m : Model univ f) :
    Model univ (fun x => pad a (f x)) := by
  obtain ⟨K,hK⟩ := m.realized
  let j : ι a → Sigma ι := Sigma.mk a
  refine ⟨?_,(sa_pad a).comp m.sa, {P | j ⁻¹' P ∈ K ∧ P ⊆ range j}, ?_⟩
  · refine (((continuous_pad a).comp m.emb.continuous).isClosedEmbedding ?_).isEmbedding
    intro x y h
    exact m.emb.injective (funext fun i => by simpa using congrFun h ⟨a,i⟩)
  · ext z
    rw [mem_realization]
    constructor
    · rintro ⟨x,rfl⟩ t ht
      constructor
      · have hz : f x ∈ realization K := hK ▸ mem_range_self x
        have he : j ⁻¹' cut (pad a (f x)) t = cut (f x) t := by
          ext i
          simp [j,cut]
        rw [he]
        exact mem_realization.mp hz t ht
      · rintro ⟨b,i⟩ hi
        by_cases h : b = a
        · subst b; exact ⟨i,rfl⟩
        · change t < pad a (f x) ⟨b,i⟩ at hi
          rw [pad,dite_eq_right h] at hi
          exact ((zero_le_I t).not_gt hi).elim
    · intro hz
      have hn : z ∘ j ∈ range f := by
        rw [hK]
        exact mem_realization.mpr fun t ht => (hz t ht).1
      obtain ⟨x,hx⟩ := hn
      refine ⟨x,?_⟩
      funext i
      change pad a (f x) i = z i
      rw [hx]
      by_cases hi : i ∈ range j
      · obtain ⟨i,rfl⟩ := hi
        simp [j]
      have h : i.1 ≠ a := by
        rcases i with ⟨b,i⟩
        change b ≠ a
        rintro rfl
        exact hi ⟨i,rfl⟩
      rw [pad,dite_eq_right h]
      exact le_antisymm (zero_le_I _) (le_of_not_gt fun e => hi ((hz 0 proper_I).2 e))

set_option maxHeartbeats 450000 in
theorem glue [Finite A] {p : B → T × X → Prop} (c : T → A)
    (hc : ∀ a, SA univ (fun t => c t = a))
    (h : ∀ a, Models (fun b (z : {t // c t = a} × X) => p b (z.1.val,z.2))) :
    Models p := by
  choose ι hi f sf m using h
  let F (z : T × X) : Sigma ι → I := pad (c z.1) (f (c z.1) (⟨z.1,rfl⟩,z.2))
  have eq (z : T × X) (a) (e : c z.1 = a) :
      F z = pad a (f a (⟨z.1,e⟩,z.2)) := by subst a; rfl
  refine ⟨Sigma ι,inferInstance,F,?_,fun t => ?_⟩
  · apply SA.glue (fun a => {z | c z.1 = a})
    · exact fun z => ⟨_,rfl⟩
    · intro a
      exact (hc a).comp SA.self.fst
    · intro a
      let g : {z : T × X // c z.1 = a} → {t // c t = a} × X := fun z => (⟨z.1.1,z.2⟩,z.1.2)
      have sg : SA univ g := by unfold g; sadef
      exact ((sa_pad a).comp ((sf a).comp sg)).congr fun z => (eq z.val a z.prop).symm
  · refine ⟨pad_model (m (c t) ⟨t,rfl⟩).1,?_⟩
    intro b x y e
    apply (m (c t) ⟨t,rfl⟩).2 b
    ext i
    have he := Set.ext_iff.mp e ⟨c t,i⟩
    simpa [support,cut,F] using he

end JSP1045.PanelGrowth.RelativeTri
#print axioms JSP1045.PanelGrowth.RelativeTri.glue
