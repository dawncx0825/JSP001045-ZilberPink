import JSP1045.PrymDivTwin
/-! Linear combination of repaired terms whose coefficients are
constant for the relative differential. -/
noncomputable section
set_option maxHeartbeats 165000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Function TopologicalSpace
open OAI.NumberTheory.Transcendence LogSch LogFam
variable {S : Scheme.{0}} {X : SFT S} {L : X.X.Line} {U V : Opens X.X}
    {s f a b t : X.X.Raw}

section
variable {A : Type} [CommRing A] {P : Prelog A}
  (D : Diff P) (s f a b : A) (u v w z : D.Omega)

lemma scaled (h : u - v = s • correction D f a) (e : D.dx b = 0) :
    b • u - b • v = s • correction D f (b * a) := by
  rw [← smul_sub,h]
  simp only [correction,Diff.dx_mul,e,smul_zero,add_zero]
  module

lemma diffed (h : u - v = s • correction D f a) (g : w - z = s • correction D f b) :
    (u - w) - (v - z) = s • correction D f (a - b) := by
  rw [sub_sub_sub_comm,h,g]
  simp only [correction,map_sub]
  module

lemma added (h : u - v = s • correction D f a) (g : w - z = s • correction D f b) :
    (u + w) - (v + z) = s • correction D f (a + b) := by
  rw [add_sub_add_comm,h,g]
  simp only [correction,map_add]
  module

end

def Twin.change (D : Twin X L U V s f a) (h : ∀ x ∈ (U ⊓ V : Opens X.X), a x = b x) :
    Twin X L U V s f b where
  l := D.l
  r := D.r
  left := D.left
  right := D.right
  sub x hx := by rw [D.sub _ hx,h x hx]

def Twin.scale (D : Twin X L U V s f a) (ht : ∀ x, X.X.𝒪.RegAt x t)
    (dt : ∀ x, ((od X).stalk x).dx (t x) = 0) :
    Twin X L U V s f (t*a) where
  l := t • D.l
  r := t • D.r
  left := fun {x} h => (ht x).smul (D.left h)
  right := fun {x} h => (ht x).smul (D.right h)
  sub x hx := scaled ((od X).stalk x) _ _ _ _ _ _ (D.sub x hx) (dt x)

def Twin.subPair (D : Twin X L U V s f a) (E : Twin X L U V s f b) :
    Twin X L U V s f (a-b) where
  l := D.l - E.l
  r := D.r - E.r
  left := D.left.sub E.left
  right := D.right.sub E.right
  sub x hx := diffed ((od X).stalk x) _ _ _ _ _ _ _ _ (D.sub x hx) (E.sub x hx)

def Twin.addPair (D : Twin X L U V s f a) (E : Twin X L U V s f b) :
    Twin X L U V s f (a+b) where
  l := D.l + E.l
  r := D.r + E.r
  left := D.left.add E.left
  right := D.right.add E.right
  sub x hx := added ((od X).stalk x) _ _ _ _ _ _ _ _ (D.sub x hx) (E.sub x hx)

set_option maxHeartbeats 280000 in
theorem Twin.sum {ι : Type} [Fintype ι] {g : ι → X.X.Raw}
    (D : ∀ i, Twin X L U V s f (g i)) :
    ∃ E : Twin X L U V s f (∑ i, g i), E.l = ∑ i, (D i).l ∧ E.r = ∑ i, (D i).r := by
  classical
  suffices h : ∀ J : Finset ι, ∃ E : Twin X L U V s f (∑ i ∈ J, g i),
      E.l = ∑ i ∈ J, (D i).l ∧ E.r = ∑ i ∈ J, (D i).r from h Finset.univ
  intro J
  induction J using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨⟨0,0,fun {x} _ => ((omega X).twist L).regAt_zero x,
      fun {x} _ => ((omega X).twist L).regAt_zero x,fun x _ => by simp [correction]⟩,rfl,rfl⟩
  | @insert i J hi ih =>
    obtain ⟨E,h₁,h₂⟩ := ih
    refine ⟨((D i).addPair E).change (fun x _ => congrFun (Finset.sum_insert hi (f := g)).symm x),?_,?_⟩
    · change (D i).l + E.l = _
      rw [h₁,Finset.sum_insert hi]
    · change (D i).r + E.r = _
      rw [h₂,Finset.sum_insert hi]

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.Twin.sum
#print axioms JSP1045.Prym.Graph.Twin.scale
#print axioms JSP1045.Prym.Graph.Twin.subPair
