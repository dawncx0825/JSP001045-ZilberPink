import JSP1045.PrymDivLogForms
import JSP1045.PrymDivPairDisplay
import OAI.NumberTheory.Transcendence.MixedTate.AV.XPairForm

/-! Every element of F¹ in the relative de Rham realization is
represented by a global logarithmic one-form, with zero endpoint
term. This statement uses the actual Cell.pairForm comparison. -/
noncomputable section
set_option maxHeartbeats 115000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Opposite Function
open OAI.NumberTheory.Transcendence Geo Cell DiffSpace Cx
attribute [local irreducible] Cx.Hom.H Cell.coh Geo.naive LogFam.space
  LogFam.Map.space LogFam.spaceScalar dRforms
attribute [local irreducible] derived sections into
  derivedF sectionsF incF leF intoF incΓF leΓF
attribute [local implicit_reducible] SnPair.openF

variable {K : Type} [Field K]
local notation "oF" => SnPair.openF (Sp K)
local notation "L₁" => logs (sectionsF 1) K
local notation "ι₁" => logsMap (incΓF 1) K

theorem log_open_form (A : Cell (SNC K)) (i : ℤ) (x : (A.coh (LogΓ K)).H i) :
    A.fromLog i ((A.cohNat (Loginto K)).H i x) =
      A.snCell.fromForms i ((A.cohAlong oF (logsOpen sections K)).H i x) := by
  have e : (A.cohAlong oF (LogOpen K)).comp (A.cohNat (Loginto K)) =
      (A.snCell.cohNat (Ninto K)).comp (A.cohAlong oF (logsOpen sections K)) := by
    rw [cohAlong_pre]
    exact (congrArg (fun α => A.cohAlong oF α) (logsMap_open (K := K) into)).trans
      (cohAlong_post (A := A) (F := oF) (logsOpen sections K) (Ninto K)).symm
  rw [fromLog_eq,fromForms_eq]
  exact congrArg (A.snCell.fromN i) (Cx.square_H_apply e x)
end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.log_open_form
