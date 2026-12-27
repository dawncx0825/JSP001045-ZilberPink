import JSP1045.PinkCuspFinal

/-! MathDB 316098 · JSP-001045 · Zilber–Pink over the complex numbers.
The quantified statement and existence of compatible models are proved together.
See lean/README.md for the definitions and verification instructions. -/
namespace JSP1045
open OAI.AlgebraicGeometry.ZilberPink Pink
open PinkBridge

theorem mathdb_316098_complete :
    (Statement.Semi ∧ Statement.Mixed) ∧
    ∃ (R : PinkBridge.Family) (s : Pink.System), s.S = spaces R ∧ FiniteOn R ∧
      ∀ (D : Datum) (K : D.Level), SheafAgreement (D := D) (s.S D K).proj :=
  zilber_pink_complete

theorem mathdb_316098 : Statement.Semi ∧ Statement.Mixed :=
  mathdb_316098_complete.1

end JSP1045
#print axioms JSP1045.mathdb_316098_complete
#print axioms JSP1045.mathdb_316098
#print axioms JSP1045.system_exists
