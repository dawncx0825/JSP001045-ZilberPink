import JSP1045.PrymNearGraph
import JSP1045.PrymNearSwap

/-! Equivariant pullback of nodal charts along a local time section. -/
noncomputable section
namespace JSP1045.Prym.Near
open Set Function Filter Topology
variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
    {q : X → B} (j : C(ℂ,B)) (d : C(X,X)) (hd : ∀ x, q (d x) = q x)

def graphDeck : C(Graph q j,Graph q j) where
  toFun z := ⟨(d z.val.1,z.val.2),(hd _).trans z.prop⟩
  continuous_toFun := ((d.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
    (continuous_snd.comp continuous_subtype_val)).subtype_mk _

lemma graphDeck_sq (hi : Involutive d) : Involutive (graphDeck j d hd) :=
  fun z => Subtype.ext (Prod.ext (hi z.val.1) rfl)

lemma graph_swap (hi : Involutive d) (p : C(X,ℂ)) (b : B) (t : B → ℂ)
    (eq : ∀ x, p x = t (q x)) (c : Continuous q) (jb : j 0 = b)
    (l : ∀ᶠ y in 𝓝 b, j (t y) = y) (r : ∀ᶠ z in 𝓝 0, t (j z) = z)
    (x : Graph q j) (hx : x.1.2 = 0) (h : SwapChart p d x.1.1) :
    SwapChart (projection q j) (graphDeck j d hd) x := by
  obtain ⟨a,ha,val,ta⟩ := graph_chart q j p b t eq c jb l r x hx
  obtain ⟨e,he,ez,w⟩ := h
  let u := graphDeck j d hd
  have fx : u x = x := by
    have fix := (w _ he).2
    exact Subtype.ext (Prod.ext (e.injOn fix.1 he (by rw [fix.2,ez]; rfl)) rfl)
  let g := a.trans e
  have hxg : x ∈ g.source := ⟨ha,by change a x ∈ e.source; rw [val];exact he⟩
  refine ⟨g.restrOpen (u ⁻¹' g.source) (g.open_source.preimage u.continuous),
    ⟨hxg,show u x ∈ g.source by rwa [fx]⟩,?_,?_⟩
  · change e (a x) = 0
    rw [val,ez]
  intro z hz
  change z ∈ g.source ∧ u z ∈ g.source at hz
  have hh := w (a z) hz.1.2
  refine ⟨(ta z hz.1.1).symm.trans hh.1,
    ⟨hz.2,show u (u z) ∈ g.source by rw [show u (u z) = z from graphDeck_sq j d hd hi z];exact hz.1⟩,?_⟩
  change e (a (u z)) = (e (a z)).swap
  have m : a (u z) = d (a z) := by rw [val,val];rfl
  rw [m,hh.2.2]

end JSP1045.Prym.Near
#print axioms JSP1045.Prym.Near.graph_swap
