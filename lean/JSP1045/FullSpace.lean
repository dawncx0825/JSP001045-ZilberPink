import JSP1045.Statement

/-! Every datum at every compact open level in the algebraic system,
with the full Hecke image definition and no predicate left to choose. -/
namespace JSP1045
open Set OAI.AlgebraicGeometry.ZilberPink AG

theorem fullSpace (s : Pink.System) (D : Pink.Datum) (K : D.Level) :
    IsCorrespondenceMixed (s.S D K) (Hecke.DoubleSpecial s D K) := by
  refine ⟨s, D, K, id, Imm.id, ?_, ?_, ?_⟩
  · rw [range_id]
    exact zc_univ
  · rw [range_id]
    exact zo_univ
  · intro Z
    rw [image_id]

theorem at_every_level (proved : CorrespondenceTarget)
    (s : Pink.System) (D : Pink.Datum) (K : D.Level) :
    Statement.Conclusion (s.S D K) (Hecke.DoubleSpecial s D K) :=
  proved _ _ (fullSpace s D K)

end JSP1045
#print axioms JSP1045.fullSpace
#print axioms JSP1045.at_every_level
