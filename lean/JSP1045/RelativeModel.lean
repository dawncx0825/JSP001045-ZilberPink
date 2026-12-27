module
public import OAI.NumberTheory.Transcendence.Geo.SA.Triangulate

/-
SPDX-License-Identifier: Apache-2.0
Parameter version of the cubical construction in OpenAI/math (OpenAI
and contributors), Geo/SA/Layer.lean and Geo/SA/Sweep.lean, at
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence
-/

/-! A cubical model for each member of a family. Parameter dependence is
semialgebraic. Continuity and the embedding condition refer only to fibers. -/
@[expose] public noncomputable section
namespace JSP1045.PanelGrowth

open Set Topology
open scoped unitInterval
open OAI.NumberTheory.Transcendence.Geo Cut

def RelativeTri (T X : Type) [SACoord T] [SACoord X] [TopologicalSpace X] : Prop :=
  ∀ {B : Type} [Finite B] (p : B → T × X → Prop), (∀ b, SA univ (p b)) →
    ∃ (ι : Type) (_ : Finite ι) (f : T × X → ι → I), SA univ f ∧
      ∀ t, Model univ (fun x => f (t,x)) ∧ ∀ b, Detect (fun x => f (t,x)) (fun x => p b (t,x))

namespace RelativeTri

variable {T X : Type} [SACoord T] [SACoord X] [TopologicalSpace X]
    [SAObject univ X] [CompactSpace X] {J : Type} [LinearOrder J] [Finite J]

private lemma capacity_sa {ι : Type} [Finite ι] {s : T → Set (Set ι)}
    (hs : ∀ P, SA univ (fun t => P ∈ s t)) {f : T → ι → I} (hf : SA univ f) :
    SA univ (fun t => capacity (s t) (f t)) := by
  apply SA.glue (fun U : Set (Set ι) => {t | s t = U})
  · exact fun t => ⟨s t,rfl⟩
  · intro U
    exact (SA.forall_finite fun P => (hs P).iff (SA.prop_const (t := P ∈ U))).congr'
      fun t => Set.ext_iff.symm
  · intro U
    apply (sa_capacity U |>.comp (hf.restrict _)).congr
    intro t
    rw [show s t.val = U from t.prop]

set_option maxHeartbeats 650000 in
theorem layer (t : RelativeTri T X)
    {g : T × X → Tile J}
    (sl : ∀ j, SA univ (fun x => (g x).lo j))
    (sh : ∀ j, SA univ (fun x => (g x).hi j))
    (cl : ∀ t j, Continuous (fun x => (g (t,x)).lo j))
    (ch : ∀ t j, Continuous (fun x => (g (t,x)).hi j))
    {B : Type} [Finite B] (p : B → T × X × I → Prop) (hp : ∀ b, SA univ (p b))
    (flat : ∀ b t x, (g (t,x)).Flat (fun y => p b (t,x,y))) :
    ∃ (ι : Type) (_ : Finite ι) (f : T × X × I → ι → I), SA univ f ∧
      ∀ t, Model univ (fun x => f (t,x)) ∧ ∀ b, Detect (fun x => f (t,x)) (fun x => p b (t,x)) := by
  let q (b : B) (c : J ⊕ J → Prop) (z : T × X) :=
    ∃ y, (g z).profile y = c ∧ p b (z.1,z.2,y)
  obtain ⟨ι,_,f,sf,m⟩ := t (Sum.elim
    (fun j x => (g x).active j)
    (fun bc : _ × _ => q bc.1 bc.2)) (by
      have sp : SA univ (fun z : (T × X) × I => (g z.1).profile z.2) := by
        apply SA.pi
        rintro (j|j) <;> simp only [Tile.profile, Sum.elim_inl, Sum.elim_inr] <;> sadef
      rintro (j|⟨b,c⟩)
      · change SA univ (fun x => (g x).active j)
        unfold Tile.active
        sadef
      · change SA univ (q b c)
        unfold q
        sadef)
  let S := fun (u : T) (j : J) => {P | ∃ x, (g (u,x)).active j ∧ support (f (u,x)) = P}
  have hs (j) (P) : SA univ (fun u => P ∈ S u j) := by
    change SA univ (fun u => ∃ x, (g (u,x)).active j ∧ support (f (u,x)) = P)
    apply SA.ex
    apply SA.and
    · unfold Tile.active
      sadef
    · refine (SA.forall_finite (p := fun z i => 0 < f z i ↔ i ∈ P) ?_).congr' ?_
      · intro i
        exact SA.iff (by sadef) SA.prop_const
      · intro z
        exact Set.ext_iff.symm
  have hv (u : T) (x : X) : (g (u,x)).Valid (Layer.cap (S u) (f (u,x))) := by
    intro j
    rw [Layer.cap,lt_capacity proper_I]
    refine ⟨?_, fun hx => ⟨_,⟨x,hx,rfl⟩,le_rfl⟩⟩
    rintro ⟨_,⟨y,hy,rfl⟩,h⟩
    exact (m u).1.upward (isOpen_lt (cl u j) (ch u j)) ((m u).2 (.inl j)) h hy
  let F := fun z : T × X × I =>
    Layer.lift (fun x => g (z.1,x)) (fun x => f (z.1,x)) (S z.1) z.2
  refine ⟨_,inferInstance,F,?_,fun u => ?_⟩
  · have sc (j) : SA univ (fun z : T × X => capacity (S z.1 j) (f z)) :=
      capacity_sa (s := fun z : T × X => S z.1 j) (fun P => (hs j P).comp SA.self.fst) sf
    apply SA.pi
    rintro (i|j|j) <;> simp only [Layer.lift, Tile.encode, Sum.elim_inl, Sum.elim_inr,
      Tile.len, Layer.cap] <;> sadef
  · have hg : Regular univ (fun x => g (u,x)) :=
      ⟨cl u,ch u,fun j => (sl j).comp (by sadef),fun j => (sh j).comp (by sadef)⟩
    refine ⟨Layer.model (f := fun x => f (u,x)) (hv u) hg (m u).1,?_⟩
    rintro b ⟨x,y⟩ ⟨x',y'⟩ e
    have eqv (a v) : p b (u,a,v) ↔ q b ((g (u,a)).profile v) (u,a) :=
      ⟨fun h => ⟨v,rfl,h⟩, fun ⟨_,h,hp⟩ => ((g (u,a)).profile_detect (flat b u a) h).mp hp⟩
    obtain ⟨h₁,h₂⟩ := Layer.support_lift (g := fun x => g (u,x)) (f := fun x => f (u,x))
      (S := S u) (p := (x,y)) (q := (x',y')) (hv u) e
    change (g (u,x)).profile y = (g (u,x')).profile y' at h₂
    change p b (u,x,y) ↔ p b (u,x',y')
    rw [eqv x y, eqv x' y', h₂]
    exact (m u).2 (.inr (b,_)) h₁

end RelativeTri
end JSP1045.PanelGrowth
#print axioms JSP1045.PanelGrowth.RelativeTri.layer
