import JSP1045.ConnectingArcs
import JSP1045.PathEstimate

/-! Short connecting paths in a semialgebraic space, with total coordinate
variation at most a constant times the box radius. -/
noncomputable section
namespace JSP1045.PanelGrowth

open Set _root_.Topology Filter
open scoped unitInterval
open OAI.NumberTheory.Transcendence Geo

variable {X : Type} [TopologicalSpace X] [SACoord X] [SASpace univ X]
    {J : Type} [Fintype J]

def Variation (f : I → J → ℝ) (R : ℝ) : Prop :=
  ∀ (n : ℕ) (t : ℕ → I), Monotone t →
    ∑ i ∈ Finset.range n, ∑ j, |f (t (i+1)) j - f (t i) j| ≤ R

local notation "T" => X × X × ℝ

set_option maxHeartbeats 750000 in
theorem short_arcs [LocallyPathConnectedSpace X] {f : X → J → ℝ}
    (sf : SA univ f) (cf : Continuous f) :
    ∃ (A : Type) (_ : Finite A) (P : A → Set T), (∀ a, SA univ (· ∈ P a)) ∧
      (∀ (y : X) r, 0 < r → ∀ᶠ x in 𝓝 y, ∃ a, (x,y,r) ∈ P a) ∧
      ∃ C : ℝ, 0 < C ∧
      ∀ a, ∃ p : ∀ z : P a, Path z.val.1 z.val.2.1,
        Continuous (fun z : (P a) × I => p z.1 z.2) ∧
        ∀ z, 0 < z.val.2.2 ∧
          (∀ t j, |f (p z t) j - f z.val.2.1 j| ≤ z.val.2.2) ∧
          Variation (f ∘ p z) (C * z.val.2.2) := by
  let S (y : X) (r : ℝ) := {x | ∀ j, |f x j - f y j| ≤ r}
  let U : Set T := {z | 0 < z.2.2 ∧ z.1 ∈ S z.2.1 z.2.2}
  have su : SA univ (· ∈ U) := by
    change SA univ (fun z : T => 0 < z.2.2 ∧ ∀ j, |f z.1 j - f z.2.1 j| ≤ z.2.2)
    sadef
  have := SASpace.subtype su
  let s (z : U) := S z.val.2.1 z.val.2.2
  let x (z : U) : s z := ⟨z.val.1,z.prop.2⟩
  let y (z : U) : s z := ⟨z.val.2.1,fun i => by simpa using z.prop.1.le⟩
  have hs : SA univ (fun w : U × X => w.2 ∈ s w.1) := by
    change SA univ (fun w : U × X => ∀ j, |f w.2 j - f w.1.1.2.1 j| ≤ w.1.1.2.2)
    sadef
  obtain ⟨A,_,Q,sq,cov,h⟩ := connecting_arcs s hs x y
    (show SA univ (fun z : U => z.val.1) by sadef) (show SA univ (fun z : U => z.val.2.1) by sadef)
  let P (a) : Set T := {z | ∃ h : z ∈ U, (⟨z,h⟩ : U) ∈ Q a}
  have sp (a) : SA univ (· ∈ P a) := SA.exists_proof su (sq a)
  refine ⟨A,inferInstance,P,sp,fun b r hr => ?_,?_⟩
  · have nb : S b r ∈ 𝓝 b := by
      apply eventually_all.mpr
      intro i
      have c : Continuous (fun a => |f a i - f b i|) := by fun_prop
      exact c.continuousAt.eventually (ge_mem_nhds (by simpa using hr : |f b i - f b i| < r))
    filter_upwards [pathComponentIn_mem_nhds nb] with a ha
    obtain ⟨p,hp⟩ := (show JoinedIn (S b r) b a from ha).symm
    have z : (a,b,r) ∈ U := ⟨hr,by simpa using hp 0⟩
    let u : U := ⟨(a,b,r),z⟩
    have j : Joined (x u) (y u) :=
      ⟨⟨⟨fun t => ⟨p t,hp t⟩,p.continuous.subtype_mk _⟩,Subtype.ext p.source,Subtype.ext p.target⟩⟩
    obtain ⟨i,hi⟩ := cov u j
    exact ⟨i,z,hi⟩
  choose p sa cp using h
  let g (a) (z : Q a × I) (i : J) := f (p a z.1 z.2).val i - f z.1.val.val.2.1 i
  have sg (a) : SA univ (g a) := by unfold g; sadef
  choose C hc var using fun a => uniform_variation_fin (sg a)
  obtain ⟨L,hL⟩ := (finite_range C).bddAbove
  refine ⟨max 1 L,lt_max_of_lt_left zero_lt_one,fun a => ?_⟩
  let j : P a → Q a := fun z => ⟨⟨z.val,z.prop.choose⟩,z.prop.choose_spec⟩
  have cj : Continuous j := by unfold j; fun_prop
  let w (z : P a) : Path z.val.1 z.val.2.1 := (p a (j z)).map continuous_subtype_val
  refine ⟨w,(cp a).comp ((cj.comp continuous_fst).prodMk continuous_snd),fun z => ?_⟩
  have rz : 0 < z.val.2.2 := (j z).val.prop.1
  have hq (t) (i) : |g a (j z,t) i| ≤ z.val.2.2 := (p a (j z) t).prop i
  refine ⟨rz,hq,fun n t ht => ?_⟩
  have cg : Continuous (fun t => g a (j z,t)) := continuous_pi fun i =>
    (((continuous_apply i).comp cf).comp (p a (j z)).continuous.subtype_val).sub (continuous_const (y := f (j z).val.val.2.1 i))
  have he := (var a (j z) cg _ hq n t ht).trans
    (mul_le_mul_of_nonneg_right ((hL (mem_range_self a)).trans (le_max_right 1 L)) rz.le)
  simpa only [g,sub_sub_sub_cancel_right] using! he

end JSP1045.PanelGrowth
#print axioms JSP1045.PanelGrowth.short_arcs
