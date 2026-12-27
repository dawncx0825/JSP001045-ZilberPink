import JSP1045.PrymNearSlide

/-! Natural transport of the quotient graph. The endpoint classes
can be read in the actual families, as only their pullbacks along
the two cut inclusions must come from the same class on the path. -/
noncomputable section
namespace JSP1045.Prym.Near
open Set Function Filter Topology
open OAI.NumberTheory.Transcendence Betti MumfordTate.M
open scoped unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {p : C(X,ℂ)} {q : C(Y,ℂ)} {r : C(Z,ℂ)} {b : C(Z,I)} {ε : ℝ} {V : Set ℂ}

def Across {f : C(X,Z)} {g : C(Y,Z)}
    (a : ∀ x, r (f x) = p x) (u : ∀ y, r (g y) = q y)
    {t : ℂ} (x : H p t) (y : H q t) :=
  ∃ z : H r t, along f a t z = x ∧ along g u t z = y

lemma across_of_pull {S : Type} [TopologicalSpace S] {F G : Type}
    [TopologicalSpace F] [TopologicalSpace G] {f : C(X,Z)} {g : C(Y,Z)}
    (a : ∀ x, r (f x) = p x) (u : ∀ y, r (g y) = q y)
    {t : ℂ} (j : C(fiber r t,S)) (k : C(fiber p t,F)) (l : C(fiber q t,G))
    (i : C(F,S)) (h : C(G,S))
    (ek : j.comp (onLevel (U := {t}) f a) = i.comp k)
    (el : j.comp (onLevel (U := {t}) g u) = h.comp l) (z : cohom ℚ S 1) :
    Across a u (pullH ℚ k 1 (pullH ℚ i 1 z)) (pullH ℚ l 1 (pullH ℚ h 1 z)) := by
  refine ⟨pullH ℚ j 1 z,?_,?_⟩ <;> unfold along <;>
    rw [← pullH_comp_apply,← pullH_comp_apply] <;> first | rw [ek] | rw [el]

namespace Corners.Comparison

variable [T2Space Z] {d : C(X,X)} {d' : C(Y,Y)} {D N : Set X} {E M : Set Y}
    {C : Corners p d D N} {K : Corners q d' E M}
    (L : C.Comparison V ε) (R : K.Comparison V ε)
    {f : C(C.A,Z)} {g : C(K.A,Z)} {i : I}
    {a : H p ε} {a' : H q ε} {x : partH p D} {x' : partH q E}

lemma rel_slide (h : Motion r b V) (cl : IsClosed V)
    (s : AtEnd C.clock r b i f) (u : ∀ y, r (g y) = K.clock y)
    (near : Across s.over u (C.cut ε a) (K.cut ε a'))
    (center : Across s.over u (C.centralCut x) (K.centralCut x'))
    (first : L.Rel a x) : R.Rel a' x' := by
  obtain ⟨w,hw,hw'⟩ := near
  obtain ⟨z,hz,hz'⟩ := center
  have eq : L.R (along f s.over 0 z) = along f s.over ε w := by
    rw [hz,hw]
    exact first
  have v := L.cutSpec.slide R.cutSpec h cl s u z w eq
  rw [hz',hw'] at v
  exact v

theorem rho_slide [T2Space X] [T2Space Y]
    (hd : Involutive d) (e : ∀ x, p (d x) = p x)
    (hd' : Involutive d') (e' : ∀ x, q (d' x) = q x)
    (h : Motion r b V) (cl : IsClosed V)
    (s : AtEnd C.clock r b i f) (u : ∀ y, r (g y) = K.clock y)
    (v : L.Q) (near : Across s.over u (C.cut ε v.val) (K.cut ε a'))
    (center : Across s.over u (C.centralCut (L.rho hd e v)) (K.centralCut x')) :
    ∃ hv : a' ∈ R.Q, R.rho hd' e' ⟨a',hv⟩ = x' :=
  (R.rel_iff hd' e' _ _).mp (L.rel_slide R h cl s u near center (L.rho_eq hd e v))

end Corners.Comparison
end JSP1045.Prym.Near
#print axioms JSP1045.Prym.Near.Corners.Comparison.rho_slide
#print axioms JSP1045.Prym.Near.across_of_pull
