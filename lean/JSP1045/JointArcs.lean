import JSP1045.UniformArcs
import JSP1045.JointPieces

/-! Continuous semialgebraic path tests over a finite semialgebraic
cover of the parameter space. Coincident marked points are allowed. -/
noncomputable section
namespace JSP1045.PanelGrowth

open Set _root_.Topology
open scoped unitInterval
open OAI.NumberTheory.Transcendence Geo Betti

variable {B : Type} [TopologicalSpace B] [Finite B] [DiscreteTopology B]
    {X : Type} [TopologicalSpace X] [SACoord X] [SASpace univ X]
    {T : Type} [TopologicalSpace T] [SACoord T] [SASpace univ T]

set_option maxHeartbeats 850000 in
theorem joint_arcs (s : T → Set X) (hs : SA univ (fun z : T × X => z.2 ∈ s z.1))
    (u : (t : T) → C(B,s t)) (hu : ∀ b, SA univ (fun t => (u t b).val))
    (pc : ∀ t, PathConnectedSpace (s t)) (b : B) :
    ∃ (A : Type) (_ : Finite A) (P : A → Set T), (∀ a, SA univ (· ∈ P a)) ∧
      (∀ t, ∃ a, t ∈ P a) ∧
      ∀ a, ∃ (m : ℕ) (l : Fin m → B)
        (p : ∀ (z : P a) (i : Fin m), Path (u z.val b) (u z.val (l i))),
        (∀ i, SA univ (fun z : (P a) × I => (p z.1 i z.2).val)) ∧
        (∀ i, Continuous (fun z : (P a) × I => (p z.1 i z.2).val)) ∧
        ∀ z, Function.Injective
          (fun x : relCohom ℂ (u z.val) 1 => fun i => relValue (u z.val) (p z i) x) := by
  obtain ⟨A,_,c,hc,h⟩ := uniform_arcs s hs u hu pc b
  choose m l p sp inj using h
  let L (a) := {t // c t = a}
  have sl (a) : SASpace univ (L a) := SASpace.subtype (hc a)
  let f (a) (z : L a × I) (i : Fin (m a)) := (p a z.1 i z.2).val
  have sf (a) : SA univ (f a) := SA.pi (sp a)
  have cf (a) (z : L a) : Continuous (fun t => f a (z,t)) := continuous_pi
    fun i => continuous_subtype_val.comp (p a z i).continuous
  choose D fd Q sq cq cov using fun a => joint_pieces (sf a) (cf a)
  let P (d : Σ a, D a) : Set T := {t | ∃ h : c t = d.1, (⟨t,h⟩ : L d.1) ∈ Q d.1 d.2}
  have hp (d) : SA univ (· ∈ P d) := SA.exists_proof (hc d.1) (sq d.1 d.2)
  refine ⟨_,inferInstance,P,hp,fun t => ?_,?_⟩
  · obtain ⟨d,hd⟩ := cov (c t) ⟨t,rfl⟩
    exact ⟨⟨c t,d⟩,rfl,hd⟩
  rintro ⟨a,d⟩
  let r : P ⟨a,d⟩ → L a := fun t => ⟨t.val,t.prop.choose⟩
  let w : P ⟨a,d⟩ → Q a d := fun t => ⟨r t,t.prop.choose_spec⟩
  have sr : SA univ r := SA.self.val.subtype_mk _
  have cw : Continuous w := by unfold w r; fun_prop
  exact ⟨m a,l a,fun t i => p a (r t) i,fun i =>
    (sp a i).comp ((sr.comp SA.self.fst).prod_mk SA.self.snd),fun i =>
    ((continuous_apply i).comp (cq a d)).comp
      ((cw.comp continuous_fst).prodMk continuous_snd),fun t => inj a (r t)⟩

end JSP1045.PanelGrowth
#print axioms JSP1045.PanelGrowth.joint_arcs
