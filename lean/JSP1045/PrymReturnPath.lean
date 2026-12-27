import OAI.NumberTheory.Transcendence.Geo.An.EtaleStep
import JSP1045.PrymPolarClear
import OAI.NumberTheory.Transcendence.Curves.Paths.EtaleApproximation
import OAI.NumberTheory.Transcendence.PeriodSystems.EtalePathAutomorphisms
import OAI.NumberTheory.Transcendence.Shared.SmoothNormal
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Polarizations.BettiTransport

/-! At an injective complex point every arithmetic loop comes from a
field automorphism. Its commutator with any analytic loop is in the
closure of the analytic loops. -/
noncomputable section
namespace JSP1045.Prym
open AlgebraicGeometry OAI.NumberTheory.Transcendence
  PeriodBounds.MarkedSystems PeriodSystems Curves.Paths

variable {H : Hall} {x : H.Pt}

theorem commutator (hx : Function.Injective x.toRingHom) (r : H.Route x x)
    (q : Path.Homotopic.Quotient x x) :
    (((H.sail q).trans r.symm).trans (H.sail q).symm).trans r ∈
      closure (Set.range (H.sail (x := x) (y := x))) := by
  have := Polar.countable H
  have := Shared.isIntegrallyClosed_of_smooth H.E H.A
  have hi : Function.Injective (H.seat x).toRingHom := by
    change Function.Injective (Sp.pt x.toRingHom).toRingHom
    rw [Sp.toRingHom_pt]
    exact hx
  obtain ⟨σ,h,e⟩ := exists_automorphism_of_etalePath (H.seat x) (H.seat x) hi hi r
  subst r
  have := EtaleAnFacts.assemblyStep
  exact returnPath_mem_closure q h.emb h.emb rfl

end JSP1045.Prym
#print axioms JSP1045.Prym.commutator
