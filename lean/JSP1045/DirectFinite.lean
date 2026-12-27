import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Compactness
import JSP1045.DirectDescent
import JSP1045.FinitePool

/-! Uniform finiteness for a fixed arithmetic instrument.  The proof uses
the cost descent, followed by the finiteness of integer equation lists.
No computability or pointwise approximation estimate is required here. -/
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates.Direct

open Period OAI.NumberTheory.Transcendence
open Groups PeriodBounds MarkedSystems Matrix
open Nonstandard ReturnEstimates

/-- Costs of the individual questions are standard in every sufficiently
good nonstandard model in which the arithmetic estimates are available. -/
theorem question_cost (l : Bridges) :
    ∀ᵂ M, ∀ {q : Query} {b}, Standard b → ☆(q.DirectRequest b) →
      Finished q.X → Standard q.price := by
  eventually M =>
  intro q b hb req fin
  obtain ⟨σ,x,v,h⟩ : ∃ (σ : Chart q.A) (x : Space q.A) (v : q.Notes),
      ☆(q.First σ x v) := by transfer [req]; exact req.first
  exact (‡(Query.limited l) (‡Query.profile q hb req fin) h).1

def BoundedStage (s : Stage) (b m : ℕ) : Prop :=
  ∀ q : Question, q.toStage = s → q.DirectRequest b → q.price ≤ m

theorem stage_bound (l : Bridges) (s : Stage) (b : ℕ)
    (fin : Native Finished s.X) : ∃ m, BoundedStage s b m := by
  by_contra bad
  have counter : ∀ m : ℕ, ∃ q : Question, q.toStage = s ∧ q.DirectRequest b ∧ m < q.price := by
    intro m
    by_contra! h
    exact bad ⟨m,fun q eq hq => h q eq hq⟩
  unfold Native at fin
  have imp : ∀ᵂ M, False := by
    eventually M =>
    obtain ⟨u,hu⟩ := Arith.satUpperN (fun i : ℕ => (i : ★ ℕ)) (by
      intro S
      refine ⟨↑(S.sup id + 1), fun i hi => ?_⟩
      exact Nat.cast_lt.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)))
    obtain ⟨q,eq,req,big⟩ : ∃ q : Query, ☆(q.toStage = s) ∧ ☆(q.DirectRequest b) ∧ u < q.price := by
      transfer
      exact counter u
    have f : Finished q.X := by
      refine (congrArg Finished ?_).mp ‡fin
      transfer [eq]
      subst s
      rfl
    have standard := ‡(question_cost l) (q := q) (‡(standard_fixed b)) (by transfer [req]; exact req) f
    obtain ⟨i,hi⟩ := standard
    exact lt_irrefl _ ((hu i).trans (big.trans_eq hi.symm))
  obtain ⟨_,ha,hf⟩ := (Arith.event.and imp).exists
  exact hf

theorem stage_finite (l : Bridges) (s : Stage) (b : ℕ)
    (fin : Native Finished s.X) :
    {Z : Set s.Space | ∃ (Y : Set s.Space) (j : s.X.patch) (z : s.Space) (O : Set s.Space),
      Question.DirectRequest (OptimizationInput.mk s Y Z j z O) b}.Finite := by
  obtain ⟨m,hm⟩ := stage_bound l s b fin
  apply (JSP1045.finite_pool s.T s.r s.J (3^m)).subset
  rintro Z ⟨Y,j,z,O,h⟩
  exact intOutput h.sub h.closed h.irr h.defined
    (Nat.pow_le_pow_right (by decide : 0 < 3) (hm _ rfl h))

end OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates.Direct
