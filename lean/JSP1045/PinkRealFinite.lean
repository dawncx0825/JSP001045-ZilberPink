/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math (OpenAI and contributors).
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/
  OAI/NumberTheory/Transcendence/Exponential/Flow/IntegralComponents.lean
  OAI/AlgebraicGeometry/ZilberPink/Pink/RealComponents.lean
Changes for JSP1045. Use the semialgebraic good-cover theorem directly
for the index of the identity component and pass from the real locus to
the full mixed domain via the unipotent exponential.
-/
import OAI.NumberTheory.Transcendence.Exponential.Flow.FieldComparison
import OAI.NumberTheory.Transcendence.Exponential.Flow.GradeComplex
import OAI.NumberTheory.Transcendence.Geo.SA.TopologyStep
import OAI.NumberTheory.Transcendence.Eff.QE
import OAI.NumberTheory.Transcendence.Eff.DNF
import OAI.NumberTheory.Transcendence.Groups.Arith.VLe
import OAI.AlgebraicGeometry.ZilberPink.Pink.ComponentAction
import OAI.AlgebraicGeometry.ZilberPink.Pink.ToricComponents

noncomputable section
namespace JSP1045.PinkBridge
open OAI.NumberTheory.Transcendence Groups Matrix Geo
open OAI.NumberTheory.Transcendence.Exponential.Flow Bridge
open OAI.AlgebraicGeometry.ZilberPink.Pink
attribute [local instance 100] LieRing.ofAssociativeRing

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
open Topology

private lemma finite_of_sa [SATopology]
    {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {X : Type} [TopologicalSpace X] [SACoord X] [SASpace Set.univ X]
    (f : X → H) (hc : Continuous f) (hs : Function.Surjective f) :
    (Subgroup.connectedComponentOfOne H).FiniteIndex := by
  obtain ⟨n, U, hu⟩ := SATopology.exists_good_cover Set.univ X
  let q : X → H ⧸ Subgroup.connectedComponentOfOne H := fun x => ↑(f x)
  have h : ∀ i, (q '' U i).Subsingleton := by
    rintro i _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have := (hu.contractible i ⟨x, hx⟩).space
    apply QuotientGroup.eq.mpr
    exact (isPreconnected_range (show Continuous (fun z : U i => (f x)⁻¹ * f z)
        by fun_prop)).subset_connectedComponent
      (x := 1) ⟨⟨x, hx⟩, inv_mul_cancel _⟩ ⟨⟨y, hy⟩, rfl⟩
  rw [Subgroup.finiteIndex_iff_finite_quotient, ← Set.finite_univ_iff]
  refine (Set.finite_iUnion (fun i => (h i).finite)).subset ?_
  intro z _
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective z
  obtain ⟨x,rfl⟩ := hs g
  obtain ⟨i,hx⟩ := hu.cover x
  exact Set.mem_iUnion.mpr ⟨i, x, hx, rfl⟩

private lemma finite_realPoints [SATopology]
    (G : Subgroup (GL ι ℂ)) (hG : CutOut ℚ (G : Set (GL ι ℂ))) :
    (Subgroup.connectedComponentOfOne (realPoints G)).FiniteIndex := by
  let I := GLRelations ℚ (G : Set (GL ι ℂ))
  let P (x : Bool × ι × ι → ℝ) := ∀ p ∈ I, MvPolynomial.aeval x p = 0
  have sa : SA Set.univ P := by
    obtain ⟨s, hs⟩ := IsNoetherian.noetherian I
    have test : SA Set.univ (fun x : Bool × ι × ι → ℝ =>
        ∀ p ∈ s, MvPolynomial.aeval x p = 0) :=
      SA.forall_mem_finset fun p _ =>
        (SA.mv_aeval p SA.self (fun _ => SA.const_univ)).eq SA.const_univ
    exact test.congr' fun x => by
      change _ ↔ I ≤ RingHom.ker (MvPolynomial.aeval x)
      rw [← hs, Submodule.span_le]
      rfl
  let M (x : Subtype P) (b : Bool) : Matrix ι ι ℝ :=
    of fun i j => x.val (b, i, j)
  have e (x : Subtype P) (b : Bool) : M x b * M x (!b) = 1 := by
    ext i j
    simpa [M, mul_apply, glVars, one_apply, sub_eq_zero] using
      x.property _ (glVars_mul_mem_GLRelations ℚ _ b i j)
  let g (x : Subtype P) : GL ι ℝ := ⟨_, _, e x false, e x true⟩
  have entries (x : Subtype P) : glEntries (g x) = x.val := by
    funext ⟨b,i,j⟩; cases b <;> rfl

  let i := IsScalarTower.toAlgHom ℚ ℝ ℂ
  let j := GeneralLinearGroup.map (n := ι) i.toRingHom
  have gm (x : Subtype P) : g x ∈ realPoints G := hG (j (g x)) fun p hp => by
    rw [aeval_glEntries_map i, entries, x.property _ hp, map_zero]
  have := SASpace.subtype sa
  refine finite_of_sa (fun x => ⟨g x, gm x⟩) ?_ ?_
  · apply Continuous.subtype_mk
    have c (b) : Continuous (fun x => M x b) :=
      continuous_matrix fun _ _ => by
        dsimp [M]
        exact (continuous_apply _).comp continuous_subtype_val
    exact Units.continuous_iff.mpr ⟨c false, c true⟩
  · intro y
    have : P (glEntries y.val) := by
      intro p hp
      apply (show Function.Injective i from i.injective)
      rw [← aeval_glEntries_map, map_zero]
      exact mem_GLRelations.mp hp (j y.val) y.property
    exact ⟨⟨_, this⟩, Subtype.ext (Units.ext rfl)⟩

end

theorem real_few (G : QGrp) : VLe (G.pts ℝ) (warm (G.pts ℝ)) := by
  have := Effective.EffQE.assemblyStep
  have := Effective.DNF.assemblyStepQE
  have := Geo.SATopology.assemblyStep
  have h := finite_realPoints G.sub
    ((bridgeEquations _).2.mpr ⟨G.closed,G.rational⟩)
  let H := realPoints G.sub
  let i : GL G.n ℝ →* GL G.n ℂ := GeneralLinearGroup.map (algebraMap ℝ ℂ)
  let f : H →* G := (i.comp H.subtype).codRestrict _ (fun x => x.property)
  let j : H →* G.pts ℝ := f.codRestrict _ (fun x => ⟨x.val,rfl⟩)
  have c : Continuous j := by
    have ci : Continuous i := by
      apply Units.continuous_map
      exact continuous_matrix fun i j => Complex.continuous_ofReal.comp (continuous_apply_apply i j)
    exact ((ci.comp continuous_subtype_val).subtype_mk _).subtype_mk _
  have v : VLe ⊤ (Subgroup.connectedComponentOfOne H) :=
    (Subgroup.relIndex_top_right _).trans_ne h.index_ne_zero
  refine ((v.map f).trans_le' ?_).trans_le ?_
  · rintro g ⟨x,hx⟩
    exact ⟨⟨x,show i x ∈ G.sub from (show i x = g.val from hx).symm ▸ g.property⟩,trivial,Subtype.ext hx⟩
  · rintro _ ⟨x,hx,rfl⟩
    apply (mem_warm _ (j x)).mpr
    simpa using c.image_connectedComponent_subset 1 ⟨x,hx,rfl⟩

/-- The unipotent translations preserve the component of every base point. -/
theorem unipotent_moves (m : PointedDomain) : m.D.stain.inside ≤ m.moves := by
  intro g hg
  obtain ⟨x,rfl⟩ := (m.D.stain.mem_iff _).mp hg
  apply m.warm_moves
  rw [← m.D.drop.ex_log]
  exact m.D.steam.heated.ex (m.D.stain.steamL_skin (m.D.drop.log_mem x))

/-- A mixed domain has finitely many connected components even before
taking the quotient by any arithmetic subgroup. -/
theorem domain_finite (D : Datum) :
    (Set.range (connectedComponent : D.X → Set D.X)).Finite := by
  let m := PointedDomain.mk D D.nonempty.some
  have v : VLe (D.P.pts ℝ) m.moves :=
    (real_few D.P).trans_le ((warm_mono le_sup_left).trans m.warm_moves)
  let H := D.P.pts ℝ
  let lift (g : H) : D.plus := ⟨g.val, D.stain.real_le_plus g.property⟩
  let I := H ⧸ m.moves.subgroupOf H
  have : Finite I := v.finite
  have : D.stain.inside.Normal := QGrp.QSub.normal_iff.mp D.drop.normal
  have := D.continuous_act
  refine (Set.finite_range (fun q : I => connectedComponent (lift q.out • m.p))).subset ?_
  rintro _ ⟨z,rfl⟩
  obtain ⟨g,rfl⟩ := D.transitive m.p z
  obtain ⟨r,hr,u,hu,e⟩ := Subgroup.mem_sup_of_normal_right.mp
    (show g.val ∈ H ⊔ D.stain.inside from g.property)
  let q : I := (⟨r,hr⟩ : H)
  let a := lift q.out
  have ha : a.val⁻¹ * r ∈ m.moves :=
    show q.out⁻¹ * (⟨r,hr⟩ : H) ∈ m.moves.subgroupOf H from QuotientGroup.eq.mp q.out_eq
  have hm : (a⁻¹ * g).val ∈ m.moves := by
    change a.val⁻¹ * g.val ∈ m.moves
    rw [← e, ← mul_assoc]
    exact mul_mem ha (unipotent_moves m hu)
  have hx : (a⁻¹ * g) • m.p ∈ connectedComponent m.p :=
    (m.moves_iff (a⁻¹ * g) m.pt).mp hm
  have c : Continuous (fun y : D.X => a • y) := continuous_const.smul continuous_id
  have hy := c.mapsTo_connectedComponent m.p hx
  change a • ((a⁻¹ * g) • m.p) ∈ connectedComponent (a • m.p) at hy
  rw [← mul_smul, mul_inv_cancel_left] at hy
  exact ⟨q,connectedComponent_eq hy⟩

end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.real_few
#print axioms JSP1045.PinkBridge.unipotent_moves
#print axioms JSP1045.PinkBridge.domain_finite
