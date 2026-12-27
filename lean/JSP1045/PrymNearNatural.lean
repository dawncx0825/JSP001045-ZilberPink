import JSP1045.PrymNearRho

/-! Functoriality of the graph of the quotient map. The target
of a family map may have fewer deleted punctures and a different cut. -/
noncomputable section
namespace JSP1045.Prym.Near
open Set Function Filter Topology
open OAI.NumberTheory.Transcendence Betti MumfordTate.M

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {p : C(X,ℂ)} {q : C(Y,ℂ)} {d : C(X,X)} {b : C(Y,Y)}
    {D N : Set X} {E M : Set Y} {ε : ℝ} {V : Set ℂ}
    {C : Corners p d D N} {K : Corners q b E M}

namespace Corners.Comparison

variable (L : C.Comparison V ε) (R : K.Comparison V ε)

def Rel (a : H p ε) (x : partH p D) : Prop := L.embed x = C.cut ε a

lemma Rel.mem {L : C.Comparison V ε} {a : H p ε} {x : partH p D}
    (h : L.Rel a x) : a ∈ L.Q := ⟨x,h⟩

lemma rel_iff [T2Space X] (hd : Involutive d) (e : ∀ x, p (d x) = p x)
    (a : H p ε) (x : partH p D) :
    L.Rel a x ↔ ∃ h : a ∈ L.Q, L.rho hd e ⟨a,h⟩ = x :=
  ⟨fun r => ⟨r.mem,(L.rho_iff hd e _ _).mpr r⟩, fun ⟨_,z⟩ => (L.rho_iff hd e _ _).mp z⟩

lemma rel_natural (f : C(X,Y)) (e : ∀ x, q (f x) = p x)
    (a : MapsTo f C.A K.A) (z : MapsTo f (punct p D) (punct q E))
    {v : H q ε} {x : partH q E} (h : R.Rel v x) :
    L.Rel (along f e ε v) (pullH ℚ (subMap f z) 1 x) := by
  let g := subMap f a
  have u (w) : K.clock (g w) = C.clock w := e w.val
  have k : C.centralCut (pullH ℚ (subMap f z) 1 x) = along g u 0 (K.centralCut x) := by
    unfold centralCut along
    rw [← pullH_comp_apply,← pullH_comp_apply]
    rfl
  change L.R (C.centralCut _) = _
  rw [k,L.cutSpec.natural R.cutSpec g u]
  change along g u ε (R.embed x) = _
  rw [show R.embed x = _ from h]
  unfold cut along
  rw [← pullH_comp_apply,← pullH_comp_apply]
  rfl

theorem rho_natural [T2Space X] [T2Space Y]
    (hd : Involutive d) (e : ∀ x, p (d x) = p x)
    (hb : Involutive b) (u : ∀ y, q (b y) = q y)
    (f : C(X,Y)) (m : ∀ x, q (f x) = p x)
    (a : MapsTo f C.A K.A) (z : MapsTo f (punct p D) (punct q E)) (v : R.Q) :
    ∃ h : along f m ε v.val ∈ L.Q,
      L.rho hd e ⟨_,h⟩ = pullH ℚ (subMap f z) 1 (R.rho hb u v) :=
  (L.rel_iff hd e _ _).mp (L.rel_natural R f m a z (R.rho_eq hb u v))

end Corners.Comparison
end JSP1045.Prym.Near
#print axioms JSP1045.Prym.Near.Corners.Comparison.rho_natural
