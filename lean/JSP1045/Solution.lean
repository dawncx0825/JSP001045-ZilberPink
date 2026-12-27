import JSP1045.FullSpace
import JSP1045.HeckeTarget
import JSP1045.HeckeUnion
import JSP1045.HeckeDimension
import JSP1045.SemiFinal
import JSP1045.MixedFinal

/-! Both universal conclusions with their common arithmetic input. -/
namespace JSP1045
open OAI.AlgebraicGeometry.ZilberPink
attribute [local instance] Tangent.Edge.current

theorem zilber_pink : Target :=
  ⟨semiabelian_finiteness, MixedProof.mixed_of_live Availability.Direct.live⟩

theorem zilber_pink_hecke : LiteralTarget :=
  (target_iff_literal Hecke.special_iff_components).mp zilber_pink

theorem zilber_pink_correspondences : SemiabelianTarget ∧ CorrespondenceTarget :=
  Hecke.operators.mp zilber_pink

/-- MathDB 316098 with the two kinds of special subvarieties written out. -/
theorem zilber_pink_original : Statement.Problem :=
  Statement.specification.mpr zilber_pink_correspondences

theorem zilber_pink_at_level (s : Pink.System) (D : Pink.Datum) (K : D.Level) :
    Statement.Conclusion (s.S D K) (Hecke.DoubleSpecial s D K) :=
  at_every_level zilber_pink_correspondences.2 s D K

end JSP1045
#print axioms JSP1045.zilber_pink
#print axioms JSP1045.zilber_pink_hecke
#print axioms JSP1045.zilber_pink_original
