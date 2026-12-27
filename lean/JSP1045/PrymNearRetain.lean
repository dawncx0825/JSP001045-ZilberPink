import JSP1045.PrymNearPuncture
import JSP1045.PrymDivNearTransport

/-! Surviving nodes have the same local swap model on the cut. -/
noncomputable section
namespace JSP1045.Prym.Near
open Set Function Filter Topology
open OAI.NumberTheory.Transcendence Betti MumfordTate.M

variable {X : Type} [TopologicalSpace X] {p : C(X,ℂ)} {d : C(X,X)}
    {D N A : Set X}

lemma SwapChart.cut {x : A} (h : SwapChart p d x.val) (o : x.val ∈ interior A)
    (hd : Involutive d) (m : MapsTo d A A) :
    SwapChart (p.comp (subVal A)) (subMap d m) x := by
  classical
  obtain ⟨e,hx,z,eq⟩ := h
  let s := subVal A ⁻¹' (e.source ∩ interior A)
  let t := e.target ∩ e.symm ⁻¹' interior A
  let g : ℂ × ℂ → A := fun z => if a : e.symm z ∈ A then ⟨_,a⟩ else x
  have ge (z) (h : z ∈ t) : (g z).val = e.symm z := by
    dsimp only [g]
    rw [dite_eq_left (show e.symm z ∈ A from interior_subset h.2)]
  have ms : MapsTo (e ∘ subVal A) s t := by
    intro y hy
    exact ⟨e.map_source hy.1,show e.symm (e y.val) ∈ interior A by rw [e.left_inv (show y.val ∈ e.source from hy.1)]; exact hy.2⟩
  let f : OpenPartialHomeomorph A (ℂ × ℂ) := {
    toFun := e ∘ subVal A
    invFun := g
    source := s
    target := t
    map_source' := ms
    map_target' := fun z hz => show (g z).val ∈ e.source ∩ interior A by
      rw [ge z hz]; exact ⟨e.map_target hz.1,hz.2⟩
    left_inv' := fun y hy => Subtype.ext ((ge _ (ms hy)).trans (e.left_inv hy.1))
    right_inv' := fun z hz => (congrArg e (ge z hz)).trans (e.right_inv hz.1)
    open_source := (e.open_source.inter isOpen_interior).preimage (subVal _).continuous
    open_target := e.isOpen_inter_preimage_symm isOpen_interior
    continuousOn_toFun := e.continuousOn.comp (subVal _).continuous.continuousOn fun _ h => h.1
    continuousOn_invFun := IsEmbedding.subtypeVal.isInducing.continuousOn_iff.mpr
      ((e.symm.continuousOn.mono inter_subset_left).congr ge) }
  refine ⟨f,⟨hx,o⟩,z,?_⟩
  intro y hy
  obtain ⟨u,v,w⟩ := eq y.val hy.1
  refine ⟨u,⟨v,?_⟩,w⟩
  change d y.val ∈ interior A
  have a : A ∈ 𝓝 (d (d y.val)) := by rw [hd]; exact mem_interior_iff_mem_nhds.mp hy.2
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [(d.continuous.tendsto (d y.val)) a] with b hb
  exact hd b ▸ m (show d b ∈ A from hb)

namespace Corners
variable (C : Corners p d D N) (hd : Involutive d) (e : ∀ x, p (d x) = p x)

def deck (hd : Involutive d) := subMap d (C.invariant hd)
lemma deck_over (hd : Involutive d) (e : ∀ x, p (d x) = p x) (z) :
    C.clock (C.deck hd z) = C.clock z := e _

theorem retained [T2Space X] (hd : Involutive d) (sw : ∀ x ∈ N, SwapChart p d x) :
    ∀ x ∈ subVal C.A ⁻¹' N, SwapChart C.clock (C.deck hd) x := by
  intro x m
  refine (sw x.val m).cut ?_ hd (C.invariant hd)
  rcases C.cover x.val with o|⟨i,h⟩
  · exact o
  exact False.elim (disjoint_left.mp C.avoids x.prop ((C.only i _ h m).symm ▸ i.prop))

end Corners
end JSP1045.Prym.Near
#print axioms JSP1045.Prym.Near.Corners.retained
