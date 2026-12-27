import JSP1045.PrymPolarMatrix
import JSP1045.PrymPolarWeight

/-! A single nonzero coefficient suffices for every subsequent
restriction, including a change of transverse parameters. -/
noncomputable section
namespace JSP1045.Prym.Polar
open AlgebraicGeometry Matrix Module
open OAI.NumberTheory.Transcendence Cell Groups PeriodBounds.GeometricFamilies
  PeriodBounds.MarkedSystems

variable {p : ℕ} [Fact p.Prime] {H : Hall}
  {n l : Type} [DecidableEq n] [Fintype n] [DecidableEq l] [Fintype l]
  {V : Panel p H n} {W : Panel p H l}

def Ready (W : Panel p H l) (r : H.A) : Prop :=
  ∀ {K : Hall} (f : Pass K H), IsUnit (f.ψ r) →
  ∀ L : ℕ, (∀ x, ((W.pull f).fiber x).F (-L) = ⊤) →
    (∀ x, ((W.pull f).fiber x).F (L + 1) = ⊥) → Nonempty (Algebraic (W.pull f) 1)

theorem ready {D : SchFT H.A} [Smooth D.π] [IsProjective D.π]
    {m : Marking H n (single D) 1} {d : Basis n H.A ((single D).HN 1)}
    (frame : m.DefinesPeriodFrame d V) (j : W.Map V) (mono : j.Mono) (h : W.Sound) :
    ∃ r : H.A, r ≠ 0 ∧ Ready W r := by
  have pp (x : H.Mark) :
      (data W x (field x)).Polarizable weilParam ((archTate (field x)).linePow (-1)) :=
    sub frame j mono x _ fun r => IntermediateField.subset_adjoin _ _ ⟨r,rfl⟩
  obtain ⟨B,r,b,u,hu,e,q⟩ := common h 1 pp
  refine ⟨r,fun hr => hu (by rw [hr,map_zero]),?_⟩
  intro K f inv L lo hi
  obtain ⟨A,hA⟩ := normalized e f inv
  exact algebraic (fun x => sub_weight D frame j mono (f.lift x)) hA
    (fun x => q (f.lift x)) L lo hi

end JSP1045.Prym.Polar
#print axioms JSP1045.Prym.Polar.ready
