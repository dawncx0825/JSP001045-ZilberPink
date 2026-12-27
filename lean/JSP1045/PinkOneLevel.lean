import JSP1045.PinkReference
import JSP1045.PinkPullCoordinates
import JSP1045.PinkOriginal

/-! Construct all levels and apply finiteness from one reference level per datum. -/
noncomputable section
namespace JSP1045.PinkBridge
open Set OAI.AlgebraicGeometry.ZilberPink AG Pink

theorem Reference.projects_exists (B : Reference) : ∃ N : B.ModelsBelow, B.Projects N := by
  have aux (D : Datum) (K : D.Level) (nk : B.Small K) :
      ∃ (P : Pink.Space D K) (b : P → (B.coords D).target),
        Morph b ∧ (∀ y, (b ⁻¹' {y}).Finite) ∧
        ∀ a x, b (P.proj a x) = (B.coords D).f (proj D (B.level D) a x) := by
    obtain ⟨C,e,h,he⟩ := pull_coordinates (B.coords D) nk.2
    obtain ⟨P,b,mb,fb,eb⟩ := C.model_at_neat nk.1
    refine ⟨P,e ∘ b,h.morph.comp mb,?_,?_⟩
    · intro y
      refine (fb (e.symm y)).subset ?_
      intro x hx
      exact e.injective ((show e (b x) = y from hx).trans (e.apply_symm_apply y).symm)
    · intro a x
      rw [Function.comp_apply,eb,he]
  choose P b mb fb eb using aux
  exact ⟨P,fun D K nk => ⟨b D K nk,mb D K nk,fb D K nk,eb D K nk⟩⟩

theorem original_from_one_level (B : Reference) (h : B.Bound) :
    Statement.Semi ∧ ∃ (R : Family) (s : Pink.System),
      s.S = spaces R ∧ FiniteOn R := by
  obtain ⟨N,p⟩ := B.projects_exists
  obtain ⟨R,_,g⟩ := Reference.extend h p
  exact ⟨zilber_pink_original.1,R,assemble g,rfl,finite_on_family g⟩

end JSP1045.PinkBridge
open JSP1045.PinkBridge
#print Reference
#print Reference.Bound
#print Coordinates
#print FiniteOn
#check JSP1045.zilber_pink_original
#check original_from_one_level
#print axioms Reference.projects_exists
#print axioms original_from_one_level
