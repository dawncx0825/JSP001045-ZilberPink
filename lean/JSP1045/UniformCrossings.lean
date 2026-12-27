module
public import JSP1045.MarkedTransport
import OAI.NumberTheory.Transcendence.Geo.SA.TopologyStep
import OAI.NumberTheory.Transcendence.Eff.QE

/-! Uniform bounds on connected coverings and on crossings of levels by
continuous semialgebraic paths. -/
@[expose] public noncomputable section
namespace JSP1045.PanelGrowth

open Set Topology
open scoped unitInterval
open OAI.NumberTheory.Transcendence Geo

variable {T : Type} [SACoord T]

theorem uniform_connected {X : Type} [SACoord X] [TopologicalSpace X] [SASpace univ X]
    {s : T → Set X} (hs : SA univ (fun z : T × X => z.2 ∈ s z.1)) :
    ∃ N : ℕ, ∀ t, ∃ (m : ℕ) (_ : m ≤ N) (U : Fin m → Set X),
      (∀ i, IsPreconnected (U i) ∧ U i ⊆ s t) ∧ (∀ x ∈ s t, ∃ i, x ∈ U i) := by
  classical
  have : SA.QE := @Effective.DNF.assemblyStepQE Effective.EffQE.assemblyStep
  have := SATopology.assemblyStep
  obtain ⟨A,_,c,r,_,_,lift⟩ := marked_transport s hs
    (fun b : Empty => b.elim) (fun b => b.elim)
  let := Fintype.ofFinite A
  have sf (a) : SASpace univ (s (r a)) := SASpace.subtype
    (hs.comp (show SA univ (fun x : X => (r a,x)) from by sadef))
  choose n V h using fun a => SATopology.exists_good_cover univ (s (r a))
  refine ⟨Finset.univ.sup n,fun t => ?_⟩
  obtain ⟨F,_,_⟩ := lift (c t)
  let e : s (r (c t)) ≃ₜ s t := F ⟨t,rfl⟩
  let f := fun x => (e x).val
  refine ⟨n (c t),Finset.le_sup (Finset.mem_univ _),fun i => f '' V (c t) i,fun i => ⟨?_,?_⟩,?_⟩
  · refine IsPreconnected.image ?_ f (show Continuous f by unfold f; fun_prop).continuousOn
    rcases (V (c t) i).eq_empty_or_nonempty with h0 | h1
    · rw [h0]; exact isPreconnected_empty
    have := ((h _).contractible i h1).space
    exact isPreconnected_iff_preconnectedSpace.mpr inferInstance
  · rintro _ ⟨x,_,rfl⟩
    exact (e x).prop
  · intro x hx
    obtain ⟨y,hy⟩ := e.surjective ⟨x,hx⟩
    obtain ⟨i,hi⟩ := (h _).cover y
    exact ⟨i,y,hi,congrArg Subtype.val hy⟩

theorem uniform_crossings {f : T × I → ℝ} (sf : SA univ f) :
    ∃ N : ℕ, ∀ u, Continuous (fun t => f (u,t)) → ∀ (r : ℝ) (n : ℕ) (t : ℕ → I),
      Monotone t → ((Finset.range n).filter (fun i =>
        r ∈ Ioo (min (f (u,t i)) (f (u,t (i+1)))) (max (f (u,t i)) (f (u,t (i+1)))))).card ≤ N := by
  let s (z : T × ℝ) := {t : I | f (z.1,t) = z.2}
  obtain ⟨N,h⟩ := uniform_connected (s := s) (by
    change SA univ (fun z : (T × ℝ) × I => f (z.1.1,z.2) = z.1.2)
    sadef)
  refine ⟨N,fun u cu r n t ht => ?_⟩
  obtain ⟨m,hm,U,V,C⟩ := h (u,r)
  let g (x : I) := f (u,x)
  let S := (Finset.range n).filter (fun i =>
    r ∈ Ioo (min (g (t i)) (g (t (i+1)))) (max (g (t i)) (g (t (i+1)))))
  have ex (i : S) : ∃ x ∈ Icc (t i.val) (t (i.val+1)), ∃ j, x ∈ U j := by
    have a : r ∈ Ioo (min (g (t i.val)) (g (t (i.val+1)))) (max (g (t i.val)) (g (t (i.val+1)))) :=
      (Finset.mem_filter.mp i.prop).2
    obtain ⟨x,hx,he⟩ := intermediate_value_uIcc (f := g) (a := t i.val) (b := t (i.val+1))
      cu.continuousOn (show r ∈ uIcc _ _ from ⟨a.1.le,a.2.le⟩)
    rw [uIcc_of_le (ht (Nat.le_succ i.val))] at hx
    exact ⟨x,hx,C x he⟩
  choose x hx j hj using ex
  have ne (i : S) : t (i.val+1) ∉ s (u,r) := by
    have a := (Finset.mem_filter.mp i.prop).2
    intro h
    change g (t (i.val+1)) = r at h
    rw [h] at a
    rcases le_total (g (t i.val)) r with e|e
    · rw [max_eq_right e] at a
      exact (lt_irrefl _) a.2
    · rw [min_eq_right e] at a
      exact (lt_irrefl _) a.1
  have diff (i k : S) (lt : i < k) (e : j i = j k) : False := by
    have a : x k ∈ U (j i) := e.symm ▸ hj k
    have q : t (i.val+1) ∈ Icc (x i) (x k) :=
      ⟨(hx i).2,(ht (show i.val+1 ≤ k.val from lt)).trans (hx k).1⟩
    exact ne i ((V _).2 ((V _).1.ordConnected.out (hj i) a q))
  have inj : Function.Injective j := by
    intro i k e
    exact le_antisymm (le_of_not_gt fun h => diff k i h e.symm)
      (le_of_not_gt fun h => diff i k h e)
  change S.card ≤ N
  exact le_trans (by simpa using Fintype.card_le_of_injective j inj) hm

end JSP1045.PanelGrowth
#print axioms JSP1045.PanelGrowth.uniform_crossings
