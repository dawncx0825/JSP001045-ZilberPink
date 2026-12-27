/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math (OpenAI and contributors).
https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/GeometricFamilies/Variation/PanelComparison.lean
https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/GeometricFamilies/LogBundle/Filtration.lean
Changes for JSP1045. Restrict to analytic period derivatives on the
smooth interior. Separate the local calculus from absolute comparisons,
arithmetic realizations and logarithmic compactification.
-/
module
import OAI.NumberTheory.Transcendence.Geo.Smooth.RingCriterion
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Cohomology.Periods
public import JSP1045.DiffCoords
public import JSP1045.DiffLocal
public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.FilteredComparison
public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Marking.Generators
import Mathlib.Analysis.Calculus.Deriv.Prod
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Marking.Pullbacks
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.HorizontalFlags
import OAI.NumberTheory.Transcendence.GeometricPeriods.ProductSystems.Gluing
import OAI.NumberTheory.Transcendence.Geo.Smooth.PD
import OAI.NumberTheory.Transcendence.IteratedPeriods.ConnectionProperties

noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies

open Function Filter _root_.Topology
open CategoryTheory AlgebraicGeometry Module Matrix
open KaehlerDifferential MarkedSystems

namespace PeriodDerivatives

variable {p : ℕ} [Fact p.Prime] {H : Hall}
  {n : Type} [DecidableEq n] [Fintype n]
  {Z : Cell (SchFT H.A)} {i : ℤ}

/-! ## From tests in marking space to marked test germs -/

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

def test (g : V → H.Mark) : LocalEvaluationFamily H.E V H.A where
  U := {x | Glass g x}
  op := isOpen_iff_mem_nhds.mpr fun _ h => Glass.eventually h
  g := H.eval ∘ g
  base _ _ := RingHom.ext (H.loc _).commutes
  hol _ _ h := Glass.hol h _

def marked (m : Marking H n Z i) (g : V → H.Mark) : FlatBettiFrame (test g) Z i n where
  b y := m.b (g y)
  flat q j :=
    have c : ContinuousOn g (test g).U := fun _ h => (Glass.cont h).continuousWithinAt
    let r : C((test g).U, H.Mark) := ⟨_, c.domRestrict⟩
    m.flat (r.comp q) j

variable (P : Panel p H n)

def sectionVal (v : n → H.A) (s : H.Mark) : n → ℂ :=
  (P.P s).val *ᵥ (H.eval s ∘ v)

/-- Candidate derivative of a section (in de Rham coordinates). -/
def Velocity (v : n → H.A) (a : n → Ω[H.A⁄ℚ]) : Prop :=
  ∀ g : Plot H, HasDerivAt (sectionVal P v ∘ g.pt)
    ((P.P (g.pt 0)).val *ᵥ (g.hit ∘ a)) 0

variable {P}


lemma fits_exists (h : ∀ v, ∃ a, Velocity P v a) : ∃ ω, P.Fits ω := by
  choose a da using fun j : n => h (Pi.single j 1)
  refine ⟨Matrix.of (fun i j => a j i), fun g i j => ?_⟩
  have e (s : H.Mark) :
      sectionVal P (Pi.single j 1) s = (P.P s).val.col j := by
    have : (H.eval s ∘ Pi.single j 1) = Pi.single j 1 := by
      ext k; rcases eq_or_ne k j with rfl|hne <;> simp [*]
    rw [sectionVal, this, mulVec_single_one]
  have d := da j g
  simp only [Function.comp_def, e] at d
  exact hasDerivAt_pi.mp d i

variable {ι : Type} [Fintype ι] {t : ι → H.A}

lemma velocity {v : n → H.A} {c : ι → n → H.A}
    (h : ∀ g : Plot H, HasDerivAt (sectionVal P v ∘ g.pt)
      (∑ l, g.hit (D ℚ H.A (t l)) • sectionVal P (c l) (g.pt 0)) 0) :
    Velocity P v (fun j => ∑ l, c l j • D ℚ H.A (t l)) := by
  intro g
  have e : g.hit ∘ (fun j => ∑ l, c l j • D ℚ H.A (t l)) =
      ∑ l, g.hit (D ℚ H.A (t l)) • (H.eval (g.pt 0) ∘ c l) := by
    ext j
    simp [LinearMap.map_smulₛₗ, Finset.sum_apply, mul_comm]
  rw [e, mulVec_sum]
  simp_rw [mulVec_smul]
  exact h g

open Geo OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Relative.GenericFiber
variable {m : Marking H n Z i} {d : Basis n H.A (Z.HN i)}
  {J : Type} [SmallCategory J] {W : Cell J} {F : J ⥤ SchFT H.A}
  (e : Z ≅ W.map F)
  (smooth : ∀ j, Smooth (F.obj j).π)
  (st : IteratedPeriods.Etale.BettiStiff Z) (st' : IteratedPeriods.Etale.BettiStiff (W.map F))
  (fin : Module.Finite H.A ((W.map F).HN i))

section
variable [Geo.Comparison]

lemma period_coords {A : Type} [CommRing A] {Z : Cell (SchFT A)}
    {t : A →+* ℂ} {b : Basis n ℚ (Z.HB (Sp.pt t) ℚ i)}
    {d : Basis n A (Z.HN i)} {P : GL n ℂ}
    (per : FitsPeriod _ b d P) (v : n → A) :
    PeriodBounds.GeometricFamilies.betti b (P.val *ᵥ (t ∘ v)) = Z.periodN t i (d.equivFun.symm v) := by
  rw [Basis.equivFun_symm_apply, map_sum]
  simp_rw [LinearMap.map_smulₛₗ]
  exact (per.expresses.mulVec _).symm

lemma read_view (h : m.DefinesPeriodFrame d P) (g : Plot H) (x) (hx : Glass g.pt x) (w) :
    sectionVal P (d.equivFun w) (g.pt x) = (marked m g.pt).view x w := by
  refine (readout_bijective (m.b (g.pt x))).1 ?_
  refine (period_coords (t := H.eval (g.pt x)) (h.period (g.pt x)) _).trans ?_
  rw [LinearEquiv.symm_apply_apply]
  exact ((marked m g.pt).is_view ⟨x, hx⟩ w).symm

variable [Betti.AnRegular]
variable {a : ι → Axis H.A} (ax : OAI.NumberTheory.Transcendence.IteratedPeriods.AxisCoordinates H.E H.A t a)

include smooth st st' fin ax

lemma velocity_katz (h : m.DefinesPeriodFrame d P) (u) :
    Velocity P (d.equivFun (Cell.pullN i e.hom u))
      (fun j => ∑ l, d.equivFun (Cell.pullN i e.hom ((a l).op W F i u)) j • D ℚ H.A (t l)) := by
  have := IsRegularRing.of_smooth H.E H.A
  apply velocity
  intro g
  obtain ⟨an, der⟩ := (marked m g.pt).diff W F e smooth st st' fin ax g.glass u
  have hh : fderiv ℂ ((test g.pt).see t) 0 1 = dview t _ g.hit :=
    (fderiv_apply_one_eq_deriv ..).trans (g.view_deriv t g.hit (fun _ => rfl)).deriv
  have p := an.differentiableAt.hasFDerivAt.hasDerivAt
  rw [der, hh] at p
  simp_rw [read_view h g _ g.glass]
  exact p.congr_of_eventuallyEq (g.glass.eventually.mono fun x hx => read_view h g _ hx _)

include e in
public lemma fits_interior (surj : Function.Surjective (Cell.pullN i e.hom))
    (h : m.DefinesPeriodFrame d P) : ∃ ω, P.Fits ω := by
  have := IsRegularRing.of_smooth H.E H.A
  apply fits_exists
  intro v
  obtain ⟨w, rfl⟩ := d.equivFun.surjective v
  obtain ⟨u, rfl⟩ := surj w
  exact ⟨_, velocity_katz e smooth st st' fin ax h u⟩

end

public lemma axes (etch : Etched t) : ∃ a, OAI.NumberTheory.Transcendence.IteratedPeriods.AxisCoordinates H.E H.A t a :=
  GeometricFamilies.Variation.axes_of_coordinates _ _ _ _ ((etched_iff t).mp etch).basis_apply

end PeriodDerivatives
end OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies
