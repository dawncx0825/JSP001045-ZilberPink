import JSP1045.Transfer
import JSP1045.HeckeComponents

/-! Restate OpenAI/math's Pink.IsMixed using the irreducible components
of Hecke images, forgetting the auxiliary set of CM points. -/
noncomputable section
namespace JSP1045
open Set OAI.AlgebraicGeometry.ZilberPink AG

def IsHeckeMixed (S : Type) [Var S] (sp : Set S → Prop) : Prop :=
  ∃ (s : Pink.System) (D : Pink.Datum) (K : D.Level) (ι : S → s.S D K),
    Imm ι ∧ ZC (range ι) ∧ ZO (range ι) ∧
    ∀ Z, sp Z ↔ ∃ e : Pink.FromSub D K, Comp (range (e.map s)) (ι '' Z)

def HeckeTarget : Prop :=
  ∀ (S : Type) [Var S] (sp : Set S → Prop), IsHeckeMixed S sp →
    ∀ V : Set S, ZI V → ZC V → {W | Maximal (Atypical sp V) W}.Finite

def LiteralTarget : Prop := SemiabelianTarget ∧ HeckeTarget

theorem target_iff_literal (h : ∀ (s : Pink.System) (D : Pink.Datum) (K : D.Level)
    (Z : Set (s.S D K)), s.Special D K Z ↔ ∃ e : Pink.FromSub D K, Comp (range (e.map s)) Z) :
    Target ↔ LiteralTarget := by
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · rintro m S v sp ⟨s,D,K,i,hi,hc,ho,hs⟩
    exact m S sp (i ⁻¹' (s.cm D K))
      ⟨s,D,K,i,hi,hc,ho,fun Z => (hs Z).trans (h s D K _).symm,rfl⟩
  · rintro m S v sp cm ⟨s,D,K,i,hi,hc,ho,hs,_⟩
    exact m S sp ⟨s,D,K,i,hi,hc,ho,fun Z => (hs Z).trans (h s D K _)⟩

end JSP1045
#print axioms JSP1045.target_iff_literal
