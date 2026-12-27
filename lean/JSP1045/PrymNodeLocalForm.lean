import JSP1045.PrymDivAntiOmega
import OAI.NumberTheory.Transcendence.Geo.Smooth.Basic

/-! A relative one-form on a smooth curve is locally r ds. -/
noncomputable section
set_option maxHeartbeats 280000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Scheme Filter Topology
open OAI.NumberTheory.Transcendence LogFam LogSch
variable {S : Scheme.{0}} {X : SFT S} {x : X.X}

lemma with_parameter {m : (omega X).Raw} (hm : (omega X).RegAt x m)
    {s : X.X.Raw} (hs : X.X.RegAt x s)
    (chart : X.π.Chart x (fun _ : Unit => s x)) :
    ∃ r : X.X.Raw, X.X.RegAt x r ∧ ∀ᶠ y in 𝓝 x,
      m y = r y • ((od X).stalk y).dx (s y) := by
  obtain ⟨a,ha⟩ := rank_one ((LogFam.ofSFT S).obj X) (unitsMap_strict X.π x) chart (m x)
  obtain ⟨r,hr,he⟩ := X.X.exists_regAt a
  let w : (omega X).Raw := fun y => ((od X).stalk y).dx (s y)
  have hw : (omega X).RegAt x w := (od X).map_dx.regAt (X.X.regAt_𝒪.mpr hs)
  have q : (omega X).RegAt x (r • w) := (X.X.regAt_𝒪.mpr hr).smul hw
  refine ⟨r,hr,hm.eventuallyEq q ?_⟩
  change m x = r x • ((od X).stalk x).dx (s x)
  rw [he]
  exact ha.symm

theorem local_coefficient {m : (omega X).Raw} (hm : (omega X).RegAt x m)
    (sm : X.π.SmoothAt x) (dim : X.π.rdim x = 1) :
    ∃ r s : X.X.Raw, X.X.RegAt x r ∧ X.X.RegAt x s ∧
    ∀ᶠ y in 𝓝 x, m y = r y • ((od X).stalk y).dx (s y) := by
  obtain ⟨z,reg,ch⟩ := sm.exists_chart_raw
  let e : Unit ≃ Fin (X.π.rdim x) := Fintype.equivOfCardEq (by simp [dim])
  have c : X.π.Chart x (fun _ : Unit => z (e ()) x) := ch.reindex e
  obtain ⟨r,hr,eq⟩ := with_parameter hm (reg (e ())) c
  exact ⟨r,z (e ()),hr,reg _,eq⟩

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.local_coefficient
