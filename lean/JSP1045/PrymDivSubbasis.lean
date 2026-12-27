import JSP1045.PrymDivMatrix
import JSP1045.PrymDivMarkLoop

/-! The monodromy matrices of a panel mapping onto the minus eigenspace. -/
noncomputable section
set_option maxHeartbeats 110000
namespace JSP1045.Prym
open AlgebraicGeometry CategoryTheory SFT
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open Betti Matrix Module

variable {n k : Type} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    {H : Hall} {X : Cell (SchFT H.A)} {i : ℤ}
    {m : Marking H n X i} {R : Panel 2 H n} {Q : Panel 2 H k}

theorem subbasis (h : X.Stiff (SFT.anOver _) H.seat)
    (frame : m.DefinesArithmeticTransport R.toArithmeticSystem) (x : H.Mark)
    (T : Module.End ℚ (X.HB (H.seat (H.loc x)) ℚ i)) {τ : Matrix n n ℚ}
    (ht : Expresses τ (T ∘ m.b x) (m.b x))
    (f : Q.Map R) (mono : f.Mono)
    (hf : LinearMap.range (Matrix.toLin' f.β) = LinearMap.ker (Matrix.toLin' (τ + 1))) :
    ∃ d : (k → ℚ) ≃ₗ[ℚ] LinearMap.ker (T + 1),
      (∀ v, (d v).val = Fintype.linearCombination ℚ (m.b x) (f.β *ᵥ v)) ∧
      ∀ (q : Path (H.loc x) (H.loc x)) y,
        h.tr ℚ i (.mk q) (d y).val = (d ((Q.betti x x (.mk q)).val *ᵥ y)).val := by
  obtain ⟨d,hd⟩ := eigen_basis (T := T) (b := m.b x) ht (F := f.β) mono hf
  refine ⟨d,hd,fun q y => ?_⟩
  have t := frame_loop h frame x q
  let a := Fintype.linearCombination ℚ (m.b x)
  have ht' (v) : h.tr ℚ i (.mk q) (a v) = a ((R.betti x x (.mk q)).val *ᵥ v) :=
    expressed (T := (h.tr ℚ i (.mk q)).toLinearMap) (b := m.b x) t v
  have eq : (R.betti x x (.mk q)).val *ᵥ (f.β *ᵥ y) = f.β *ᵥ ((Q.betti x x (.mk q)).val *ᵥ y) := by
    rw [mulVec_mulVec,mulVec_mulVec,frame_sub f]
  exact (congrArg (h.tr ℚ i (.mk q)) (hd y)).trans
    ((ht' _).trans ((congrArg a eq).trans (hd _).symm))

end JSP1045.Prym
#print axioms JSP1045.Prym.subbasis
