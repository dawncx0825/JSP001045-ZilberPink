import JSP1045.PrymNodeLocalForm
import JSP1045.PrymDivClassAll

/-! All numerator terms, including the corrections at infinity, are
expanded in the same local parameter and the same inverse frame. -/
noncomputable section
set_option maxHeartbeats 300000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Scheme Filter Topology
open OAI.NumberTheory.Transcendence LogFam LogSch
variable {S : Scheme.{0}} {X : SFT S} {x : X.X} {L : X.X.Line}
    {ι : Type} [Finite ι] {v : X.X.Raw}

def InBasis (X : SFT S) (v s : X.X.Raw) (m : (omega X).Raw) (a : X.X.Raw)
    (z : X.X) := v z • m z = a z • ((od X).stalk z).dx (s z)

lemma twisted_basis (hv : (L⁻¹).RegAt x v) {s : X.X.Raw} (hs : X.X.RegAt x s)
    (chart : X.π.Chart x (fun _ : Unit => s x)) {m : (omega X).Raw}
    (hm : (omega X).TwRegAt L x m) :
    ∃ a : X.X.Raw, X.X.RegAt x a ∧ ∀ᶠ z in 𝓝 x, InBasis X v s m a z := by
  have h : (omega X).RegAt x (v • m) := by simpa using hm.smul hv
  exact with_parameter h hs chart

theorem common_basis (hv : (L⁻¹).RegAt x v)
    (sm : X.π.SmoothAt x) (dim : X.π.rdim x = 1)
    {d a : (omega X).Raw} {b : ι → (omega X).Raw}
    (hd : (omega X).TwRegAt L x d) (ha : (omega X).TwRegAt L x a)
    (hb : ∀ i, (omega X).TwRegAt L x (b i)) :
    ∃ (s u w : X.X.Raw) (r : ι → X.X.Raw),
      X.X.RegAt x s ∧ X.X.RegAt x u ∧ X.X.RegAt x w ∧ (∀ i, X.X.RegAt x (r i)) ∧
      ∀ᶠ z in 𝓝 x, InBasis X v s d u z ∧ InBasis X v s a w z ∧
        ∀ i, InBasis X v s (b i) (r i) z := by
  obtain ⟨q,rq,ch⟩ := sm.exists_chart_raw
  let e : Unit ≃ Fin (X.π.rdim x) := Fintype.equivOfCardEq (by simp [dim])
  let s := q (e ())
  have c : X.π.Chart x (fun _ : Unit => s x) := ch.reindex e
  have hs : X.X.RegAt x s := rq _
  obtain ⟨u,ru,eu⟩ := twisted_basis hv hs c hd
  obtain ⟨w,rw',ew⟩ := twisted_basis hv hs c ha
  choose r rr er using fun i => twisted_basis hv hs c (hb i)
  exact ⟨s,u,w,r,hs,ru,rw',rr,eu.and (ew.and (eventually_all.mpr er))⟩

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.common_basis
