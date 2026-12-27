import JSP1045.MarkLogBlade
import JSP1045.MarkSound
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Shrinking

/-
SPDX-License-Identifier: Apache-2.0
The local basis argument adapts OpenAI/math (OpenAI and contributors).
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/
OAI/NumberTheory/Transcendence/PeriodBounds/GeometricFamilies/Cohomology/Periods.lean
Here we trivialize the relative logarithmic bundle before passing to the interior.
-/

noncomputable section
namespace JSP1045.BettiFrame.LogModel
open OAI.NumberTheory.Transcendence
open AlgebraicGeometry CategoryTheory Module Cell Geo Function Groups Matrix
open PeriodBounds.GeometricFamilies PeriodBounds.MarkedSystems
open scoped TensorProduct

variable {H : Hall}

private theorem at_point {M : Type} [AddCommGroup M] [Module H.A M]
    [Module.Finite H.A M] [Module.Projective H.A M] (s : H.Mark) :
    ∃ r : H.A, H.loc s r ≠ 0 ∧
      ∀ {B : Type} [CommRing B] (t : H.A →+* B), IsUnit (t r) →
      ∀ {N : Type} [AddCommGroup N] [Module B N] (f : M → N), IsBC t f → Module.Free B N := by
  let p := RingHom.ker (H.eval s)
  have : p.IsPrime := RingHom.ker_isPrime _
  let R := Localization.AtPrime p
  have := Module.finitePresentation_of_projective H.A M
  have : Module.Free R (R ⊗[H.A] M) := Module.free_of_flat_of_isLocalRing
  have loc : Localizes (algebraMap H.A R) p.primeCompl := by
    unfold Localizes
    rw [toAlgebra_algebraMap]
    exact inferInstanceAs (IsLocalization p.primeCompl R)
  obtain ⟨r,hr,a⟩ := (IsBC.tensor H.A R M).spread_basis loc (Module.Free.chooseBasis R _)
  refine ⟨r,hr,?_⟩
  intro B _ t h N _ _ f hf
  obtain ⟨b,-⟩ := a t h f hf
  exact Module.Free.of_basis b

variable [Mixed] [LogFam.EvalFacts] {C : Cell (SchFT H.A)}

theorem local_free (hC : Compatible C) (s : H.Mark) (i : ℤ) :
    ∃ (J : Hall) (u : Pass J H) (r : H.A), u.Inlet r ∧ u.lift J.zero = s ∧
      ∀ {D : Cell (SchFT J.A)} {f : Along D C (Sp.map u.ψ)}, f.IsCart → Module.Free J.A (D.HN i) := by
  let : GeometricPeriods.Tin := GeometricPeriods.Tin.of_prerequisites
  obtain ⟨X,⟨e⟩⟩ := hC
  have f := filtered X
  have := f.finite i
  have := f.projective i
  obtain ⟨r, hr, a⟩ := at_point (M := LH X i) s
  obtain ⟨J,u,hu,hz⟩ := Pass.inlet_mark s r hr
  refine ⟨J,u,r,hu,hz,?_⟩
  intro D g hg
  have := IsRegularRing.of_smooth J.E J.A
  have : Module.Free J.A (LH (outer X u.ψ) i) :=
    a u.ψ hu.unit _ (f.bc u.ψ i)
  let c := (cart X u.ψ).rcomp e.hom
  let w : D ≅ inside (outer X u.ψ) := hg.isoBC ≪≫ c.isoBC.symm
  exact Module.Free.of_equiv (LinearEquiv.ofBijective _ (enter_bijective w i))

theorem period_bc_all (hC : Compatible C) (i : ℤ) (t : H.A →+* ℂ) :
    IsBC t (C.periodN t i) := by
  obtain ⟨X,⟨e⟩⟩ := hC
  have := IsRegularRing.of_smooth H.E H.A
  exact period_base_change e.symm i (filtered X) t

theorem frame [Module.Free H.A (C.HN 1)] {n : Type} (hC : Compatible C)
    (m : Marking H n C 1) :
    Nonempty (Basis n H.A (C.HN 1)) := by
  let d := Module.Free.chooseBasis H.A (C.HN 1)
  let b := C.castBasis _ _ _ ℂ (m.b H.zero)
  let u := (period_bc_all hC 1 (H.eval H.zero)).basis d
  exact ⟨d.reindex (u.indexEquiv b)⟩

end JSP1045.BettiFrame.LogModel
#print axioms JSP1045.BettiFrame.LogModel.local_free
#print axioms JSP1045.BettiFrame.LogModel.frame

