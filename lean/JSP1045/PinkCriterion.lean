import JSP1045.PinkNecessary
import JSP1045.PinkOneLevel

/-! Exact uniformization criterion and scope of the original proof. -/
noncomputable section
namespace JSP1045.PinkBridge
open Set OAI.AlgebraicGeometry.ZilberPink AG Pink

theorem original_from_seed (c : ClassNumbers) (A : Seed) (h : A.Bound) :
    Statement.Semi ∧ ∃ (R : Family) (s : Pink.System),
      s.S = spaces R ∧ FiniteOn R := by
  obtain ⟨B,b⟩ := A.reference h c
  exact original_from_one_level B b

theorem system_iff :
    Nonempty Pink.System ↔ ClassNumbers ∧ ∃ A : Seed, A.Bound := by
  constructor
  · rintro ⟨s⟩
    exact necessary s
  · rintro ⟨c,A,h⟩
    obtain ⟨B,b⟩ := A.reference h c
    obtain ⟨N,p⟩ := B.projects_exists
    obtain ⟨_,_,g⟩ := Reference.extend b p
    exact ⟨assemble g⟩

/-- This includes analytic agreement at every point of every system.
Existence of a system is precisely the extra assertion above. -/
theorem original_with_stalks :
    Statement.Problem ∧ ∀ (s : Pink.System) (D : Datum) (K : D.Level),
      SheafAgreement (D := D) (s.S D K).proj :=
  ⟨zilber_pink_original,all_stalks⟩

end JSP1045.PinkBridge
open JSP1045.PinkBridge
#print ClassNumbers
#print AdelicFinite
#print Seed
#print Seed.Bound
#print SheafAgreement
#check original_from_seed
#check system_iff
#check original_with_stalks
#print axioms original_from_seed
#print axioms system_iff
#print axioms original_with_stalks
