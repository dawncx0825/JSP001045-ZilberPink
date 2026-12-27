import OAI.NumberTheory.Transcendence.Geo.Affine.LowForms
import OAI.NumberTheory.Transcendence.Geo.Log.SecInto
import OAI.NumberTheory.Transcendence.Geo.Deligne.HodgeComparison

/-! On a punctured smooth proper curve the filtered log complex is
acyclic in degree two. This is the obstruction group for gluing two
local logarithmic differentials. -/
noncomputable section
set_option maxHeartbeats 370000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Opposite Function
open OAI.NumberTheory.Transcendence Geo Cell
attribute [local irreducible] Cx.Hom.H Geo.naive DiffSpace.derived DiffSpace.sections
variable [HodgeComparison] {K : Type} [Field K] (s : K →+* ℂ)

include s in
theorem log_vanish (P : SNC K) [IsAffine P.U.X] (dim : ∀ x, P.U.π.rdim x < (2 : ℤ))
    (p : ℤ) : Subsingleton (((LogF K p).obj (op P)).H 2) := by
  let : CharZero K := s.charZero
  have := NΓ_subsingleton_high P.U dim
  have : Subsingleton (((N K).obj (op P.U)).H 2) :=
    (Ninto_qiso_affine P.U 2).2.subsingleton
  have : Subsingleton ((((SnPair.openF (Sp K)).op ⋙ N K).obj (op P)).H 2) := this
  have : Subsingleton (((Log K).obj (op P)).H 2) :=
    (LogOpen_qiso (op P) 2).1.subsingleton
  exact (injective_Loginc s 2 p P).subsingleton

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.log_vanish
