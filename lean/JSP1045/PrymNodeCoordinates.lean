import JSP1045.PrymNodeCommon
import OAI.NumberTheory.Transcendence.Geo.Smooth.Affine

/-! Retain the étale coordinate at all points in the same neighborhood. -/
noncomputable section
set_option maxHeartbeats 300000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Scheme Filter Topology
open OAI.NumberTheory.Transcendence LogFam LogSch
variable {S : Scheme.{0}} {X : SFT S} {x : X.X} {L : X.X.Line}
    {ι : Type} [Finite ι] {v : X.X.Raw}

theorem common_chart (hv : (L⁻¹).RegAt x v)
    (sm : X.π.SmoothAt x) (dim : X.π.rdim x = 1)
    {d a : (omega X).Raw} {b : ι → (omega X).Raw}
    (hd : (omega X).TwRegAt L x d) (ha : (omega X).TwRegAt L x a)
    (hb : ∀ i, (omega X).TwRegAt L x (b i)) :
    ∃ (s u w : X.X.Raw) (r : ι → X.X.Raw),
      X.X.RegAt x s ∧ X.X.RegAt x u ∧ X.X.RegAt x w ∧ (∀ i, X.X.RegAt x (r i)) ∧
      ∀ᶠ z in 𝓝 x, X.π.Chart z (fun _ : Unit => s z) ∧ InBasis X v s d u z ∧ InBasis X v s a w z ∧
        ∀ i, InBasis X v s (b i) (r i) z := by
  obtain ⟨q,rq,ch⟩ := sm.exists_chart_raw
  let e : Unit ≃ Fin (X.π.rdim x) := Fintype.equivOfCardEq (by simp [dim])
  let s := q (e ())
  have c : X.π.Chart x (fun _ : Unit => s x) := ch.reindex e
  have hs : X.X.RegAt x s := rq _
  obtain ⟨u,ru,eu⟩ := twisted_basis hv hs c hd
  obtain ⟨w,rw',ew⟩ := twisted_basis hv hs c ha
  choose r rr er using fun i => twisted_basis hv hs c (hb i)
  exact ⟨s,u,w,r,hs,ru,rw',rr,
    (Scheme.Hom.Chart.eventually (fun _ : Unit => s) c (fun _ => hs)).and
    (eu.and (ew.and (eventually_all.mpr er)))⟩

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.common_chart
