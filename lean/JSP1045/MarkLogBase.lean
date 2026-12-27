/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math (OpenAI and contributors).
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/
OAI/NumberTheory/Transcendence/PeriodRelations/LogCharts/Forms.lean
Changes for JSP1045. Specialize to cells on smooth affine parameter spaces.
-/
import JSP1045.MarkLogFrame
import OAI.NumberTheory.Transcendence.Geo.Log.EvalSpec
import OAI.NumberTheory.Transcendence.DiffSh.LogSubsheaf
import OAI.NumberTheory.Transcendence.Geo.Log.Boundary

import OAI.NumberTheory.Transcendence.PeriodRelations.GoodPair.RegularBase
import OAI.NumberTheory.Transcendence.Geo.Along.RBC
import OAI.NumberTheory.Transcendence.Geo.Smooth.PD
import OAI.NumberTheory.Transcendence.Geo.QC.SpreadBasis
import OAI.NumberTheory.Transcendence.Geo.Log.Injective
import OAI.NumberTheory.Transcendence.LogFam.AlgebraicForms
import OAI.NumberTheory.Transcendence.Geo.Log.ResidueSpec
import OAI.NumberTheory.Transcendence.Geo.Log.Barrier
import OAI.NumberTheory.Transcendence.Geo.Log.TwistExact
import OAI.NumberTheory.Transcendence.Deep.Frob.LiftExchange
import OAI.NumberTheory.Transcendence.Geo.Log.Open
import OAI.NumberTheory.Transcendence.Geo.Log.WedgeSh
import OAI.NumberTheory.Transcendence.Geo.Log.FormsBC
import OAI.NumberTheory.Transcendence.Geo.Proj.UnitOpen
import OAI.NumberTheory.Transcendence.Geo.QC.Affine

noncomputable section
namespace JSP1045.BettiFrame.LogModel
open OAI.NumberTheory.Transcendence
open AlgebraicGeometry CategoryTheory
open Geo PeriodRelations Filter Topology LogSch

section
variable {A : Type} [CommRing A] (X : SNC A)
variable [IsRegularRing A]

lemma boundary : X.family.Boundary X.D := by
  refine ⟨X.snc, ?_⟩
  change Eq (α := PrelogSh X.bar.X.𝒪)
    (divisorial X.bar.X (Set.range X.j.hom)).log (ofDivisors X.D).log
  have e : Set.range X.j.hom = {x | ∀ i, x ∉ (X.D i).support} := Set.ext X.range
  rw [e]
  exact GoodPair.divisorial_eq X.snc

end
open LogSch LogFam

private lemma affine_of_local {X Y : Scheme.{0}} (f : Y ⟶ X) [IsOpenImmersion f]
    (h : ∀ x : X, ∃ t : X.Raw, X.RegAt x t ∧
      ∀ᶠ p in 𝓝 x, p ∈ Set.range f ↔ IsUnit (t p)) :
    IsAffineHom f := by
  apply isAffineHom_of_forall_exists_isAffineOpen
  intro x
  obtain ⟨t,r,hn⟩ := h x
  obtain ⟨V,hV,ho,hx⟩ := mem_nhds_iff.mp (r.eventually.and hn)
  obtain ⟨U,a,hx,i⟩ := exists_isAffineOpen_mem_and_subset (U := ⟨V,ho⟩) hx
  have rt : X.RegOn U t := fun _ hy => (hV (i hy)).1
  refine ⟨U,hx,a,?_⟩
  have e : U ⊓ f.opensRange = U ⊓ X.unitOpen t := by
    ext p
    exact and_congr_right (fun hp => ((hV (i hp)).2).trans (rt p hp).mem_unitOpen.symm)
  rw [← f.isAffineOpen_iff_of_isOpenImmersion, f.image_preimage_eq_opensRange_inf,
    inf_comm, e, rt.unitOpen_eq]
  exact a.basicOpen _

variable {ι : Type}

section

variable {K : Type} [CommRing K] [Algebra ℚ K]
    {A B : LogFam (units (Sp K))} {D : ι → A.X.IdealSheafData}

variable (h : A.Boundary D)
include h

omit [Algebra ℚ K] in
private lemma raw (x : A.X) (i : ι) :
    ∃ m : A.log.Raw, A.log.RegAt x m ∧
      ∀ᶠ p in 𝓝 x, (D i).stalk p = Ideal.span {A.total.α p (m p)} := by
  induction h using Boundary.inductionOn with
  | case D f s =>
    obtain ⟨m,hm⟩ := LogSch.exists_generator (s.sncAt x) i
    obtain ⟨m,r,rfl⟩ := (ofDivisors D).log.sheets.exists_regAt m
    refine ⟨m, r, ((s.sncAt x).fgAt i).eventually_eq
      (Scheme.IdealSheafData.fgAt_span_singleton
        ((ofDivisors D).X.regAt_𝒪.mp (PrelogSh.raw_regAt r))) hm⟩

omit [Algebra ℚ K] in
private lemma free_all (x : A.X) (z : ι → A.total.M x)
    (hz : ∀ i, (D i).stalk x = Ideal.span {A.total.α x (z i)}) : (A.log.stalk x).IsFreeChart z := by
  induction h using Boundary.inductionOn with | case _ _ s =>
    exact LogSch.free_all (s.sncAt x) z hz

private lemma barrier [Fintype ι] (x : A.X) (z : ι → A.total.M x)
    (hz : ∀ i, (D i).stalk x = Ideal.span {A.total.α x (z i)}) :
    A.diff.Barrier x (∏ i, z i) := by
  classical
  have F : Module.Free (A.X.Os x) (A.diff.stalk x).Omega := (h.vb x).free
  have log := A.total.isLog x
  have chart := free_all h x z hz
  intro n
  conv => rhs; rw [map_prod, ← Finset.prod_pow]
  refine Diff.twistExact_monomial (A := A.X.Os x) (D := A.diff.stalk x)
    (θ := (A.diff.stalk x).dlog _) log ?_ chart
    (fun i => isRegular_iff_mem_nonZeroDivisors.mpr
      ((h.snc.sncAt x).generator_regular i (hz i))) (fun _ => n) (Diff.d_Dlog ..) ?_
  · rintro _ ⟨y,rfl⟩
    exact (((units _).isLog _).isUnit_iff.mp (trivialAt_units _ _ y)).map _
  · intro i ni v e j hj
    rw [e, chart.multiplicity_pow log ni, chart.multiplicity_prod log ni]
    let f := ((IsLocalRing.residue (A.X.Os x)).comp (A.π.hom.spStalk x)).comp (algebraMap ℚ K)
    simpa [chart.multiplicity_gen log ni] using
      (f.injective.ne (Nat.cast_injective (R := ℚ) |>.ne hj.ne'))

variable (j : B ⟶ A) [IsOpenImmersion j.hom.hom]
    (hj : j.hom.IsStrict)
    (r : ∀ p, p ∈ Set.range j.hom.hom ↔ ∀ i, p ∉ (D i).support)

include r

omit [IsOpenImmersion j.hom.hom] in
private lemma punctured (x : A.X) :
    ∃ z : A.log.Raw, A.log.RegAt x z ∧
      (∀ᶠ p in 𝓝 x, p ∈ Set.range j.hom.hom ↔ IsUnit (A.log.raw z p)) ∧
      A.diff.Barrier x (z x) := by
  have := h.snc.finite
  let := Fintype.ofFinite ι
  choose z rz hz using raw h x
  refine ⟨∏ i, z i, Finset.prod_induction _ _ (fun _ _ p q => p.mul q)
    (A.log.sheets.regAt_one x) (fun i _ => rz i), ?_, ?_⟩
  · filter_upwards [eventually_all.mpr hz] with p hp
    rw [r, map_prod, Finset.prod_apply, IsUnit.prod_univ_iff]
    refine forall_congr' fun i => ?_
    rw [Scheme.IdealSheafData.mem_support_iff_stalk_ne_top, not_not, hp i]
    exact Ideal.span_singleton_eq_top
  · rw [Finset.prod_apply]
    exact barrier h x _ (fun i => (hz i).self_of_nhds)

include hj

private lemma qiso : j.allows.map.cx.rg.Qiso := by
  have : IsAffineHom j.hom.hom := affine_of_local _ (fun x => by
    obtain ⟨z,rz,n,-⟩ := punctured h j r x
    exact ⟨_, A.X.regAt_𝒪.mp (PrelogSh.raw_regAt rz), n⟩)
  have q (i) := (h.vb.piece i).qc
  have bc (i) : (j.allows.pieceMap i).IsBC := fun y => (j.omegaBC_open hj y).piece i
  have b := B.diff.isGE.boundedBelow
  apply CxSh.Arrow.qisoRg_of_Radjoint _ b
  have e := CxSh.pushToR_qiso_affine _ j.hom.hom b
    (fun i => ⟨(B.diff.piece i).action, (bc i).qc (q i)⟩)
  refine e.comp (f := j.allows.map.cx.base.adjoint _ rfl) (fun x => ?_)
  obtain ⟨z,rz,n,hb⟩ := punctured h j r x
  exact j.allows.qiso_barrier
    (fun i y => (bc i y).bijective (j.hom.bijective_stalkMap'_ring y _ rfl))
    (fun i => q i x) rz n hb

attribute [local irreducible] CxSh.Arrow.rg

private lemma qiso_open :
    (j.eval DiffSpace.derived).Qiso :=
  qiso h j hj r

end

attribute [local irreducible] DiffSpace.derived LogFam.space LogFam.Map.space

variable {A B : Type} [CommRing A] [CommRing B]

lemma regular (R : Type) [CommRing R] [Algebra ℚ R] [Algebra.Smooth ℚ R] :
    IsRegularRing R :=
  IsRegularRing.of_smooth ℚ R

variable [IsRegularRing A] [IsRegularRing B]
variable (X : SNC A) (W : Cell (SNC A))

lemma qiso_app [Algebra ℚ A] :
    ((LogOpen A).app (.op X)).Qiso := by
  have : IsOpenImmersion X.logJ.hom.hom := inferInstanceAs (IsOpenImmersion X.j.hom)
  exact qiso_open (boundary X) X.logJ X.logJ_strict X.range

lemma qiso_restrict [Algebra ℚ A] : (restrict W).Qiso :=
  W.qiso_cohAlong _ (fun _ => qiso_app _)

/-! ## Base change -/

lemma cart_isBC (u : Sp B ⟶ Sp A) : (X.cart u).log.IsBC :=
  ⟨(boundary (X.baseChange u)).strict (boundary X) (X.cart u).log.hom (fun _ => rfl),
    unitsMap_strict u, (X.cart u).bar.pb⟩

lemma flat : X.family.FlatFamily :=
  ⟨inferInstanceAs (Flat X.bar.π), (boundary X).vb⟩

attribute [local irreducible] Cell.coh Cell.cohNat

variable [EvalFacts]
variable {F : DiffSpace.Theory}
attribute [local irreducible] LogFam.spaceScalar Scheme.Hom.spSections

lemma finite_app (hF : DiffSpace.IsDR F) :
    ((logs F A).obj (.op X)).IsHFinite A := by
  have : IsIso (𝟙 (Sp A)) := inferInstance
  have h := EvalFacts.eval_finite (X := SnPair.log (Sp A)) hF (𝟙 (Sp A))
    (fun x => x.projective) (fun x => (flat x).admissible) (.op X)
  exact h

lemma finite :
    (W.coh (Log A)).IsHFinite A :=
  Cell.isHFinite_coh (Log A) W (fun _ => finite_app _ .all)

attribute [local implicit_reducible] SnPair.baseChangeFunctor
attribute [local instance] Cx.ScalarF.comp'

lemma rbc_app (t : A →+* B) (hF : DiffSpace.IsDR F) :
    ((logsBase F t).app (.op X)).RBC t := by
  have : IsIso (𝟙 (Sp A)) := inferInstance
  have : IsIso (𝟙 (Sp B)) := inferInstance
  have h := EvalFacts.eval_rbc hF t (𝟙 (Sp A)) (𝟙 (Sp B)) (f := SnPair.logBase (Sp.map t))
    (fun x => (flat x).admissible) (fun x => inferInstanceAs (IsSFT x.bar.π))
    ⟨unitsMap_strict _, fun x => cart_isBC x _⟩
    ((Category.comp_id _).trans (Category.id_comp _).symm) (.inr flat) (.op X)
  exact h

lemma rbc (t : A →+* B) : (base W t).RBC t :=
  W.rbc_cohAlong _ _ (fun _ => rbc_app _ t .all)


end JSP1045.BettiFrame.LogModel
#print axioms JSP1045.BettiFrame.LogModel.qiso_restrict
#print axioms JSP1045.BettiFrame.LogModel.rbc
