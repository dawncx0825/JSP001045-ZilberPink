import JSP1045.PrymDivMasks
import JSP1045.PrymDivAnchorPair
/-! Potentials at the two ends of a transition. The two extensions
need agree only at nodes. No value on the complement of the
corresponding window is used for computing increments. -/
noncomputable section
set_option maxHeartbeats 205000
namespace JSP1045.Prym.Graph
open scoped Classical
open AlgebraicGeometry CategoryTheory Function TopologicalSpace Set
open OAI.NumberTheory.Transcendence Geo Cell
variable {K : Type} [Field K] (P : SNC K)
    {b : (Sp K).pt ℂ} {V : Opens P.bar.X}


structure ExactData (a : CechPair P (leftOpen P) V) (b : (Sp K).pt ℂ)
    (l r : P.bar.pt b → ℂ) where
  f : P.bar.X.Raw
  g : P.bar.X.Raw
  left : P.bar.X.RegOn (leftOpen P) f
  right : P.bar.X.RegOn V g
  dl : ∀ x ∈ (leftOpen P), a.l x = (P.family.diff.stalk x).dx (f x)
  dr : ∀ x ∈ V, a.r x = (P.family.diff.stalk x).dx (g x)
  lv : ∀ x, x.val.support ∈ (leftOpen P) → l x = x.val.eval f
  rv : ∀ x, x.val.support ∈ V → r x = x.val.eval g
  jump : ∀ x, x.val.support ∈ ((leftOpen P) ⊓ V : Opens P.bar.X) → l x - r x = 2 * x.val.eval a.f

variable {N : Type} (J : N → P.bar.pt b)
    (alone : ∀ z, (J z).val.support ∈ (leftOpen P) → (J z).val.support ∉ V)
    {f : P.bar.X.Raw}

include alone in
theorem deleted_potential (reg : P.bar.X.𝒪.RegOn V f) :
    ∃ l r : P.bar.pt b → ℂ, Nonempty (ExactData P (nodePair P reg (leftOpen P)) b l r) ∧
      ∀ z, let m : ℂ := if (J z).val.support ∈ Set.range P.j.hom then 0 else -2
           l (J z) = m * (J z).val.eval f ∧ r (J z) = m * (J z).val.eval f := by
  classical
  let h := -(f+f)
  let r₀ := fun x : P.bar.pt b => x.val.eval h
  let l := fun x : P.bar.pt b => if x.val.support ∈ (leftOpen P) then (0:ℂ) else r₀ x
  let r := fun x : P.bar.pt b => if x.val.support ∈ V then r₀ x else l x
  have e (x : P.bar.pt b) : r₀ x = -2 * x.val.eval f := by
    simp only [r₀,h,map_neg,map_add]; ring
  refine ⟨l,r,⟨⟨0,h,P.bar.X.regOn_zero _,?_,?_,?_,?_,?_,?_⟩⟩,?_⟩
  · exact ((P.bar.X.regOn_𝒪.mp reg).add (P.bar.X.regOn_𝒪.mp reg)).neg
  · intro x _
    exact (map_zero (P.family.diff.stalk x).dx).symm
  · intro x _
    change -((P.family.diff.stalk x).dx (f x) + (P.family.diff.stalk x).dx (f x)) =
      (P.family.diff.stalk x).dx (-(f x + f x))
    rw [map_neg,map_add]
  · intro x hx
    simp only [l,ite_eq_left hx,map_zero]
  · intro x hx
    exact ite_eq_left hx
  · intro x hx
    change l x - r x = 2 * x.val.eval f
    have A : x.val.support ∈ leftOpen P := hx.1
    have B : x.val.support ∈ V := hx.2
    simp only [r,ite_eq_left B,e,l,ite_eq_left A]; ring
  · intro z
    by_cases m : (J z).val.support ∈ (leftOpen P)
    · have m' : (J z).val.support ∈ range P.j.hom := m
      simp only [l,r,ite_eq_left m,ite_eq_right (alone z m),ite_eq_left m',zero_mul,and_self]
    · have m' : (J z).val.support ∉ range P.j.hom := m
      simp only [l,r,ite_eq_right m,ite_eq_right m',e,ite_self,and_self]

include alone in
theorem marked_potential (reg : P.bar.X.𝒪.RegOn (leftOpen P) f) (x : P.bar.X)
    (hx : x ∈ (leftOpen P)) (eval : ∀ z, (J z).val.support ∈ (leftOpen P) →
      (J z).val.eval f = if (J z).val.support = x then 1 else 0) :
    ∃ l r : P.bar.pt b → ℂ, Nonempty (ExactData P (anchorPair P reg V) b l r) ∧
      ∀ z, let m : ℚ := if (J z).val.support = x then 2 else 0
           l (J z) = algebraMap ℚ ℂ m ∧ r (J z) = algebraMap ℚ ℂ m := by
  classical
  let h := f + f
  let l := fun y : P.bar.pt b => if y.val.support ∈ (leftOpen P) then y.val.eval h else 0
  let r := fun y : P.bar.pt b => if y.val.support ∈ V then (0:ℂ) else l y
  refine ⟨l,r,⟨⟨h,0,?_,P.bar.X.regOn_zero _,?_,?_,?_,?_,?_⟩⟩,?_⟩
  · exact (P.bar.X.regOn_𝒪.mp reg).add (P.bar.X.regOn_𝒪.mp reg)
  · intro y _
    exact (map_add (P.family.diff.stalk y).dx (f y) (f y)).symm
  · intro y _
    exact (map_zero (P.family.diff.stalk y).dx).symm
  · intro y hy
    exact ite_eq_left hy
  · intro y hy
    simp [r,hy]
  · intro y hy
    change l y - r y = 2 * y.val.eval f
    have A : y.val.support ∈ leftOpen P := hy.1
    have B : y.val.support ∈ V := hy.2
    simp only [l,r,h,ite_eq_left A,ite_eq_left B,map_add]; ring
  · intro z
    by_cases m : (J z).val.support ∈ (leftOpen P)
    · simp only [l,r,h,ite_eq_left m,ite_eq_right (alone z m),map_add,eval z m]
      split <;> norm_num
    · have m' : (J z).val.support ≠ x := fun h => m (h.symm ▸ hx)
      simp only [r,l,ite_eq_right m,ite_eq_right m',map_zero,ite_self,and_self]

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.deleted_potential
#print axioms JSP1045.Prym.Graph.marked_potential


