import JSP1045.PinkBridge
import JSP1045.Solution

/-! The link to the submitted proof. The two required geometric inputs
remain visible. Neither their joint existence nor a canonical choice is asserted. -/
namespace JSP1045.PinkBridge
open Set OAI.AlgebraicGeometry.ZilberPink AG Pink

theorem finite_on_realizations (R : Family) (H : Refinements R)
    (D : Datum) (K : D.Level) {X : Type} [Var X] (i : X → (R D K).carrier)
    (hi : Imm i) (hc : ZC (range i)) (ho : ZO (range i)) :
    Statement.Conclusion X (fun Z => special (R D K) (i '' Z)) :=
  coverage zilber_pink_original.2 H D K i hi hc ho

end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.finite_on_realizations
