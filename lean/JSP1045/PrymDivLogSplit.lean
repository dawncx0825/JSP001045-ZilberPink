import JSP1045.PrymDivLogVanish

/-! Identify the obstruction group with derived cohomology of the
form-degree truncation of the actual sheaf on the compactification. -/
noncomputable section
set_option maxHeartbeats 105000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Opposite
open OAI.NumberTheory.Transcendence Geo DiffSpace
attribute [local irreducible] CxSh.sectionCx CxSh.god CxSh.Arrow.rg
  CxSh.Arrow.onSection CxSh.intoRsections

theorem filtered_eval (A : DiffSpace) (p : ℤ) :
    (derivedF p).obj A = (A.diff.cdga.cx.cut p).cx.Rsections := rfl

attribute [local irreducible] derivedF Theory.obj

variable [HodgeComparison] {K : Type} [Field K] (s : K →+* ℂ)

include s in
theorem log_split (P : SNC K) [IsAffine P.U.X] (dim : ∀ x, P.U.π.rdim x < (2 : ℤ)) :
    Subsingleton ((P.family.diff.cdga.cx.cut 1).cx.Rsections.H 2) := by
  have van : Subsingleton (((derivedF 1).obj P.family.space).H 2) :=
    log_vanish s P dim 1
  rw [filtered_eval] at van
  exact van

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.log_split
