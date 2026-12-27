import JSP1045.Solution

/-!
MathDB 316098 · JSP-001045 · Zilber–Pink over the complex numbers

Run sh check.sh from the repository root. See lean/README.md for the
toolchain, source pins, statement correspondence and verification scope.
The two predicates are expanded in lean/JSP1045/Statement.lean.
-/

theorem JSP1045.mathdb_316098 :
    JSP1045.Statement.Semi ∧ JSP1045.Statement.Mixed :=
  JSP1045.zilber_pink_original

#print axioms JSP1045.mathdb_316098
#print axioms JSP1045.zilber_pink_original
#print axioms JSP1045.zilber_pink_at_level
