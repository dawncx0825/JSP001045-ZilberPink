/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math (OpenAI and contributors).
https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodRelations/Adelic/Relative/BettiMarking.lean
https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/IteratedPeriods/HorizontalFrames.lean
https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodRelations/Adelic/GaussManin/Connection.lean
Changes for JSP1045. Restrict to analytic period derivatives on the
smooth interior. Separate the local calculus from absolute comparisons,
arithmetic realizations and logarithmic compactification.
-/
module
public import OAI.NumberTheory.Transcendence.Geo.Katz.HConn
public import OAI.NumberTheory.Transcendence.Geo.Log.Dx
public import OAI.NumberTheory.Transcendence.Cell.RelativePeriods
public import OAI.NumberTheory.Transcendence.Geo.Log.SmoothPull
public import OAI.NumberTheory.Transcendence.Geo.Log.StrictSmooth
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Polynomial

@[expose] public noncomputable section


namespace OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Relative

open AlgebraicGeometry Matrix Filter
open CategoryTheory Module Cell
open scoped Topology Polynomial

attribute [local instance 2500] Ring.toIntAlgebra AddCommGroup.toIntModule

variable {d : ℤ}
variable {A B : Type} [CommRing A] [CommRing B]
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

namespace GenericFiber

variable (A) in
structure Axis where
  B : Type
  [commRing : CommRing B]
  poly : B[X] →+* A
  ét : poly.Etale

namespace Axis

attribute [instance] commRing

open Polynomial LogFam LogSch

variable (a : Axis A)

abbrev t := a.poly Polynomial.X
abbrev const := a.poly.comp Polynomial.C
abbrev proj := unitsMap (Sp.map a.const)

def dt : a.proj.OneForm :=
  a.proj.family.diff.dx (spScalars _ a.t)

lemma fp : a.const.FinitePresentation :=
  RingHom.FinitePresentation.comp (by
    let := a.poly.toAlgebra
    have : Algebra.Etale a.B[X] A := a.ét
    exact RingHom.finitePresentation_algebraMap.mpr inferInstance)
    (RingHom.finitePresentation_algebraMap.mpr inferInstance)

lemma chart (x : Sp A) :
    (Sp.map a.const).Chart x (fun _ : Unit => spScalars _ a.t x ()) := by
  rw [spScalars, Scheme.Hom.spSections_apply, Scheme.Hom.spStalk_apply,
    Scheme.Hom.spCoord_def, Scheme.Hom.id_rawMap]
  exact Sp.chart_map a.fp (a.ét.formallyEtale.formalChart_polynomial Polynomial.X (by simp)) x

lemma dt_basis (x : Sp A) :
    ∃ b : Basis Unit ((Sp A).Os x) ((a.proj.family.diff.stalk x).Omega),
      b () = a.dt x () := by
  have s : a.proj.IsStrict := unitsMap_strict _
  exact ⟨a.proj.family.strictBasis (s x) (a.chart x),
    a.proj.family.strictBasis_apply (s x) (a.chart x) ()⟩

variable {J : Type} [SmallCategory J]

lemma transv {F : J ⥤ SchFT A} (sm : ∀ j, Smooth (F.obj j).π) :
    Transverse (F ⋙ ofSFT _) a.proj a.dt := by
  constructor
  · intro x z
    obtain ⟨b,hb⟩ := a.dt_basis x
    have h := b.sum_repr z
    rw [Fintype.sum_unique, hb] at h
    exact ⟨_,h⟩
  · intro j
    refine unimodular_strict _ _ _ (unitsMap_strict _)
      (Scheme.Hom.smooth_iff_forall_smoothAt.mp (sm j)) (fun x => ?_)
    obtain ⟨b,hb⟩ := a.dt_basis x
    exact ⟨b.coord (), by rw [← hb]; simp⟩

variable (W : Cell J) {F : J ⥤ SchFT A}

variable {R : Type} [CommRing R]
variable {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]

def pullOp (e : M ≃ₗ[R] N) (d : AddMonoid.End N) : AddMonoid.End M :=
  (e.symm.toLinearMap.toAddMonoidHom.comp d).comp e.toLinearMap.toAddMonoidHom

lemma map_pullOp (e : M ≃ₗ[R] N) (d : AddMonoid.End N) (x) :
    e (pullOp e d x) = d (e x) := e.apply_symm_apply _

def op (F : J ⥤ SchFT A) (d : ℤ) :
    AddMonoid.End ((W.map F).HN d) :=
  pullOp (W.mapN F d) (katz (F ⋙ ofSFT _) a.proj a.dt W d)

lemma op_eq (x) :
    W.mapN F d (a.op W F d x) =
      katz (F ⋙ ofSFT _) a.proj a.dt W d (W.mapN F d x) :=
  map_pullOp _ _ _

end Axis
end GenericFiber
end OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Relative

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open PeriodRelations PeriodRelations.Adelic.Relative.GenericFiber
open AlgebraicGeometry CategoryTheory KaehlerDifferential Filter TopologicalSpace
open scoped _root_.Topology
open LogFam

@[expose] public section

/--
Coordinates and corresponding axes.
The axes are projections relative to which to compute directional
Katz operators via the one-direction Katz formula (`Axis.op`).
-/
structure AxisCoordinates (E A : Type) [CommRing E] [CommRing A] [Algebra E A]
    {ι : Type} (t : ι → A) (a : ι → Axis A) : Prop where
  basis : ∃ b : Module.Basis ι A Ω[A⁄E], ∀ i, b i = D E A (t i)
  self (i) : (a i).t = t i
  other (i j) : j ≠ i → ∃ c, (a i).const c = t j
  factor (i) : ∃ σ, (a i).const.comp σ = algebraMap E A

end

end OAI.NumberTheory.Transcendence.IteratedPeriods
