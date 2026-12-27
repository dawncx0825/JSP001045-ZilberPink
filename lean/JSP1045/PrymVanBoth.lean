import JSP1045.PrymVanAnti

/-! A single rank-one variation separates both vectors and covectors. -/
noncomputable section
namespace JSP1045.Prym.Vanishing
open OAI.NumberTheory.Transcendence MumfordTate.M
open Set Function Filter Topology Betti Pencil Milnor Curves Plane VanPacket Module Matrix

def Separating {G E : Type} [AddCommGroup E] [Module ℚ E]
    (ρ : G → (E ≃ₗ[ℚ] E)) : Prop :=
  ∃ m : G, (∃ l : Dual ℚ E, ∀ x, l x = 0 → ρ m x = x) ∧
    (∀ x, (∀ g, ρ m (ρ g x) = ρ g x) → x = 0) ∧
    ∀ l : Dual ℚ E, (∀ g x, l (ρ g (ρ m x)) = l (ρ g x)) → l = 0

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
    {F : VanPacket X (B × ℂ)} {s : B} {N : Set (F.PB s)} {a b c : F.good}
    {Y P : Type} [TopologicalSpace Y] [TopologicalSpace P] {G : VanPacket Y P}
    {D : Deck F}

theorem PencilH1.separating (p : PencilH1 F s N) (R : Rescale D G s) (hd : D.Ambient)
    (a : F.good) [Nontrivial (kernel F a)] :
    Separating (action (F := F) (a := a) (b := a)) := by
  have live := R.live p hd a
  have ne : N.Nonempty := by
    by_contra h
    obtain ⟨x,hx⟩ := exists_ne (0 : kernel F a)
    exact hx (p.detect live x fun z hz => (h ⟨z,hz⟩).elim)
  obtain ⟨z,hz⟩ := ne
  obtain ⟨U,hU,h⟩ := p.node hz
  obtain ⟨ε,m,_,_,⟨k,hk⟩,_⟩ := h U subset_rfl hU
  let q : πpath a m.base := .mk (p.joined.joined a m.base).some
  let T := (q.trans m.loop).trans q.symm
  have conj (y) (hy : y ∈ N) {δ} (n : Meridian F.good (line s (F.pr s y)) δ) :
      ∃ g : πpath n.base a, ∀ x : kernel F n.base,
        action T (action g x) = action g (action n.loop x) := by
    obtain ⟨l,r,hr,ok⟩ := p.links y z hy hz
    obtain ⟨g,hg⟩ := n.conjugate m l r hr ok
    refine ⟨g.trans q.symm,fun x => ?_⟩
    simp only [T,action_trans,symm_act]
    rw [← action_trans g m.loop,hg,action_trans]
  refine ⟨T,⟨(k.comp (kernel F m.base).subtype).comp (action q).toLinearMap,?_⟩,?_,?_⟩
  · intro x hx
    have f : action m.loop (action q x) = action q x := Subtype.ext (hk _ hx)
    simp only [T,action_trans,f,act_symm]
  · intro x hx
    apply p.detect live
    intro y hy δ n r
    obtain ⟨g,e⟩ := conj y hy n
    have a := hx (r.trans g)
    rw [action_trans r g,e] at a
    exact congrArg Subtype.val ((action g).injective a)
  · intro l hl
    apply p.dual_detect R hd l
    intro y hy δ n r x
    obtain ⟨g,e⟩ := conj y hy n
    have t := hl (g.symm.trans r) (action g x)
    simpa only [action_trans,e,act_symm] using t

end JSP1045.Prym.Vanishing
#print axioms JSP1045.Prym.Vanishing.PencilH1.separating
