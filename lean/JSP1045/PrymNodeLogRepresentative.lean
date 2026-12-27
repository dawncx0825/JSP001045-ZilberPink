import JSP1045.PrymDivPoles
import JSP1045.PrymNodeLogRaw
import JSP1045.PrymDivPairFlag

/-! The marked divisor has the empty boundary. Hence every element of
the first filtration step admits a global logarithmic representative
with no endpoint correction, on the chosen compactification itself. -/
noncomputable section
set_option maxHeartbeats 295000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Opposite
open OAI.NumberTheory.Transcendence LogSch LogFam Geo Cx Cell DiffSpace
attribute [local implicit_reducible] SnPair.openF
variable {K : Type} [Field K] [HodgeComparison]
    (P : SNC K) {D : SchFT K} [Smooth D.π] [IsProjective D.π] (j : D ⟶ P.U)

theorem log_global_represent (σ : K →+* ℂ) (x : (pair j).HD 1)
    (hx : x ∈ (pair j).FD 1 1) :
    ∃ l : (logOmega P).Raw, ∃ h : ∀ t, (logOmega P).RegAt t l,
      let r := ((logsOpen sections K).app (op P)).f 1 (globalOne P.family.diff h)
      PairFormCycle j r 0 ∧ pairForm j 1 r 0 = x := by
  let f : SnPair.compact D ⟶ P := ⟨j ≫ P.j,j,(Category.id_comp _).symm⟩
  obtain ⟨a,_,e⟩ := pair_log_target f σ x hx
  obtain ⟨l,h,u⟩ := global_raw_form P.family.diff a
  refine ⟨l,h,?_⟩
  rw [u]
  exact e

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.log_global_represent
