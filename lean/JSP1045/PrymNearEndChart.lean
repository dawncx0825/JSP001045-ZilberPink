import JSP1045.PrymNearSelection

/-! Restriction of a relative nodal chart to the time section at one
endpoint. The radius and both inner and outer cuts are unchanged. -/
noncomputable section
namespace JSP1045.Prym.Near
open Set Filter Topology Metric Function
open scoped unitInterval

variable {X Y S B : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace S] [TopologicalSpace B] {a : S → B} {t : S → ℂ}
    {p : X → S} {d : X → X} {J : Ribbon a t} {i : I}
    {m : C(Y,ℂ)} {u : C(Y,Y)} {f : C(Y,X)} {x : X}

structure Endpoint (p : X → S) (d : X → X) (J : Ribbon a t) (i : I)
    (m : C(Y,ℂ)) (u : C(Y,Y)) (f : C(Y,X)) : Prop where
  emb : IsEmbedding (fun y => (f y,m y))
  axis : ∀ y, p (f y) = J.j (i,m y)
  full : ∀ z w, p z = J.j (i,w) → ∃ y, f y = z ∧ m y = w
  deck : ∀ y, f (u y) = d (f y)
  clock : ∀ y, m (u y) = m y

namespace Endpoint
variable (H : Endpoint p d J i m u f) (W : Window p d J x)
include H

lemma axis_eq (y : Y) : (a ∘ p) (f y) = J.q i := by
  rw [comp_apply,H.axis,J.axis]

lemma time_eq (y : Y) (n : ‖m y‖ < J.δ) : (t ∘ p) (f y) = m y := by
  rw [comp_apply,H.axis]
  exact J.right _ n

lemma restore (z : Y) (h : f z ∈ W.c.e.source) :
    W.c.e.symm (J.q i,(W.c.e (f z)).2) = f z := by
  rw [← H.axis_eq z,← W.c.axis _ h,Prod.mk.eta,W.c.e.left_inv h]

lemma patch (y : Y) (hy : f y ∈ W.c.e.source) (zm : m y = 0)
    (zy : (W.c.e (f y)).2 = 0) :
    ∃ c : Corner m u y, (c.outer ⊆ f ⁻¹' W.c.e.source) ∧
      ∀ z, z ∈ c.inner ↔ f z ∈ W.inner ∧ m z ∈ ball 0 J.δ := by
  classical
  let e := fun z : Y => (W.c.e (f z)).2
  let b := ball (0 : ℂ × ℂ) W.R
  let A := {z | f z ∈ W.c.e.source ∧ e z ∈ b ∧ m z ∈ ball 0 J.δ}
  let v := fun w : ℂ × ℂ => W.c.e.symm (J.q i,w)
  have aux : ∀ w, ∃ z, w ∈ b → f z = v w ∧ m z = w.1*w.2 := by
    intro w
    by_cases h : w ∈ b
    · obtain ⟨z,k⟩ := H.full _ _ (W.level i w h)
      exact ⟨z,fun _ => k⟩
    exact ⟨y,fun k => (h k).elim⟩
  choose g hg using aux
  have eg (w) (h : w ∈ b) : e (g w) = w := by
    unfold e
    rw [(hg w h).1];unfold v;rw [W.c.e.right_inv (W.room' h)]
  have level (z : Y) (h : z ∈ A) : m z = (e z).1 * (e z).2 :=
    (H.time_eq z (mem_ball_zero_iff.mp h.2.2)).symm.trans (W.c.value _ h.1)
  have cv : ContinuousOn v b := W.c.e.symm.continuousOn.comp
    (continuous_const.prodMk continuous_id).continuousOn fun _ h => W.room' h
  let k : OpenPartialHomeomorph Y (ℂ × ℂ) := {
    toFun := e
    invFun := g
    source := A
    target := b
    map_source' := fun _ h => h.2.1
    map_target' := fun w h => ⟨by rw [(hg w h).1];exact W.c.e.map_target (W.room' h),
      by rwa [eg _ h],by rw [(hg w h).2];exact mem_ball_zero_iff.mpr (W.bound_time h)⟩
    left_inv' := fun z h => H.emb.injective (Prod.ext
      ((hg _ h.2.1).1.trans (H.restore W z h.1)) ((hg _ h.2.1).2.trans (level z h).symm))
    right_inv' := eg
    open_source := by
      have o : IsOpen (f ⁻¹' (W.c.e.source ∩ W.c.e ⁻¹' (Prod.snd ⁻¹' b))) :=
        (W.c.e.isOpen_inter_preimage (isOpen_ball.preimage continuous_snd)).preimage f.continuous
      have h : IsOpen (m ⁻¹' ball 0 J.δ) := isOpen_ball.preimage m.continuous
      rw [preimage_inter] at o
      have q := o.inter h
      rw [inter_assoc] at q
      exact q
    open_target := isOpen_ball
    continuousOn_toFun := (W.c.e.continuousOn.comp f.continuous.continuousOn fun _ h => h.1).snd
    continuousOn_invFun := H.emb.isInducing.continuousOn_iff.mpr
      ((cv.prodMk (continuous_fst.mul continuous_snd).continuousOn).congr fun w h =>
        Prod.ext (hg w h).1 (hg w h).2) }
  have chart (z) (h : z ∈ A) : m z = (e z).1 * (e z).2 ∧ u z ∈ A ∧ e (u z) = (e z).swap := by
    obtain ⟨s,r⟩ := W.c.deck _ h.1
    have q : e (u z) = (e z).swap := by unfold e;rw [H.deck,r]
    refine ⟨level z h,⟨by rwa [H.deck],?_,by rw [H.clock];exact h.2.2⟩,q⟩
    rw [q,mem_ball_zero_iff,Prod.norm_def,max_comm]
    exact mem_ball_zero_iff.mp h.2.1
  have mem : y ∈ A := ⟨hy,by unfold e;rw [zy];exact mem_ball_self W.pos,zm.symm ▸ mem_ball_self J.pos⟩
  refine ⟨⟨k,mem,zy,chart,W.R,W.pos,Subset.rfl⟩,fun _ h => h.1.1,fun z => ?_⟩
  constructor
  · intro h
    have hz : z ∈ A := h.1
    refine ⟨⟨hz.1,?_,h.2⟩,hz.2.2⟩
    rw [W.c.axis _ hz.1,H.axis_eq]
    exact W.near i
  · rintro ⟨h,n⟩
    exact ⟨⟨h.1,ball_subset_ball (half_le_self W.pos.le) h.2.2,n⟩,h.2.2⟩

end Endpoint
end JSP1045.Prym.Near
#print axioms JSP1045.Prym.Near.Endpoint.patch
