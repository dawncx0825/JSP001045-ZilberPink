/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math (OpenAI and contributors).
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/
  OAI/NumberTheory/Transcendence/MixedTate/Nori/CurveSliceStep.lean
  OAI/NumberTheory/Transcendence/PeriodRelations/Proper/Curve/Marking.lean
Changes for JSP1045. Slice directly over the complex numbers, allow
coincident sections of the semiabelian target, and retain the induced
Hodge quotient with its geometric source.
-/
import JSP1045.MarkFiber
import OAI.NumberTheory.Transcendence.MixedTate.Nori.MarkAffine
import OAI.NumberTheory.Transcendence.Geo.Affine.WeakLefschetz
import OAI.NumberTheory.Transcendence.Geo.Affine.Ambient
import OAI.NumberTheory.Transcendence.Geo.Point.Section
import OAI.NumberTheory.Transcendence.Geo.Point.ProdProperty
import OAI.NumberTheory.Transcendence.Geo.An.SFT
import OAI.NumberTheory.Transcendence.Geo.An.Connectivity
import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Compactification
import OAI.NumberTheory.Transcendence.Geo.PD.Smooth
import OAI.NumberTheory.Transcendence.Geo.Smooth.Criterion
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import OAI.NumberTheory.Transcendence.Geo.Deligne.BaseChange
import OAI.NumberTheory.Transcendence.Geo.Deligne.Density
import OAI.NumberTheory.Transcendence.Geo.Gauge.FinBasis

noncomputable section
namespace JSP1045.BettiFrame
open Function AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Groups
open SFT Cell PeriodBounds.GeometricFamilies
attribute [local instance] expTheory AGp.GeometryTheory.assemblyStep
local notation "σC" => RingHom.id ℂ

namespace Curve
variable {A X : SchFT ℂ}

private lemma lift_marker (p : A ⟶ X) (surj : Surjective (p.an q))
    (x : base (Sp ℂ) ⟶ X) :
    ∃ a, a ≫ p = x := by
  obtain ⟨x,rfl⟩ := X.sectionEquiv.surjective x
  obtain ⟨z,hz⟩ := surj ((X.sectionEquiv x).pt (basePt q))
  have h : x ∈ Set.range p.pt := by
    rw [p.ratPt_mem_range]
    refine ⟨z.val.support, ?_⟩
    have h := congrArg (fun y => y.val.support) hz
    simp only [section_eval_val, Scheme.pt.support_map] at h
    exact h
  obtain ⟨a,rfl⟩ := h
  exact ⟨A.sectionEquiv a,rfl⟩

private lemma inj_pullB (p : A ⟶ X)
    (h : Injective (Betti.pullH ℚ (p.an q) 1)) :
    Injective (pullB q ℚ 1 (singleMap p)) := by
  intro x y e
  apply (singleB q ℚ 1 X).injective
  apply h
  rw [← singleB_pullB, ← singleB_pullB, e]

private theorem curveSlice (jou : TopAffine.WeakJouanolou) (slice : WeakLefschetz.Slice)
    (X : SchFT ℂ) [IsQuasiProjective X.π] [Smooth X.π] [PathConnectedSpace (X.pt q)]
    {I : Type} [Finite I] (d : I → (base (Sp ℂ) ⟶ X)) :
    ∃ (U : SchFT ℂ) (u : I → (base (Sp ℂ) ⟶ U)) (f : U ⟶ X),
      Smooth U.π ∧ (∀ y, U.π.rdim y = 1) ∧ PathConnectedSpace (U.pt q) ∧
      IsAffine U.X ∧ Injective u ∧ (∀ i, u i ≫ f = d i) ∧
      Injective (pullB q ℚ 1 (singleMap f)) := by
    obtain ⟨A,p,σ,hp,hA,hconn,hσ⟩ := jou σC X
    have := p.smooth_π
    choose a ha using fun i => lift_marker p (fun x => ⟨_, hσ x⟩) (d i)
    obtain ⟨b,binj,hb⟩ := markAffine a
    let L := A.prod (A1 ℂ)
    have : IsAffine L.X := prod_isAffine ..
    have : PathConnectedSpace (L.pt q) :=
      let e := ((prodPtHomeo A _ q).trans ((Homeomorph.refl _).prodCongr
        (A1.anHomeomorph q))).symm
      e.surjective.pathConnectedSpace e.continuous
    have := (L.connected_complex_pt_iff q).mp inferInstance
    let z : L.X := Classical.ofNonempty
    let m := L.π.rdim z
    have hm : 1 ≤ m := by
      dsimp only [m, L]; rw [rdim_prod, A1.rdim_π]; omega
    obtain ⟨U,f,u,_,hu,sU,dU,aU,cU,iU⟩ := slice σC L m
      (fun x => L.π.isLocallyConstant_rdim.apply_eq_of_preconnectedSpace x z) b 1 one_pos hm
    refine ⟨U,u,f ≫ fst A (A1 ℂ) ≫ p, sU,dU,cU, aU, ?_, ?_, ?_⟩
    · intro i j e; apply binj; rw [← hu, ← hu, e]
    · intro i
      rw [← Category.assoc, hu, ← Category.assoc, hb, ha]
    · rw [pullB, singleMap_comp, pullS_comp, singleMap_comp, pullS_comp]
      refine (inj_pullB f (iU 1 (by norm_num))).comp
        ((bijective_pullB_affine _ _ _ _).1.comp (inj_pullB p ?_))
      have e : (p.an q).comp σ = .id _ := ContinuousMap.ext hσ
      suffices h : LeftInverse (Betti.pullH ℚ σ 1) (Betti.pullH ℚ (p.an q) 1) from h.injective
      intro x
      rw [← LinearMap.comp_apply, ← Betti.pullH_comp, e, Betti.pullH_id]
      rfl


open Scheme

private lemma point_cartier {Y Z S : Scheme.{0}} (f : Y ⟶ S) [Smooth f]
    (d : ∀ y, f.rdim y = 1) (z : Z ⟶ Y)
    [IsClosedImmersion z] [Etale (z ≫ f)] : z.ker.IsCartier := by
  suffices h : f.SNC (fun _ : Unit => z.ker) from h.isCartier ()
  have hz := Hom.smoothIdeal_ker_iff.mpr
    (show Smooth (z ≫ f) ∧ _ from ⟨inferInstance,fun _ => f.smoothAt _⟩)
  have ran := z.support_ker.trans z.isClosedEmbedding.isClosed_range.closure_eq
  rw [Hom.snc_iff]
  intro x
  by_cases h : x ∈ Set.range z
  swap
  · exact .of_inactive (fun _ hi => h (ran.le hi)) (f.smoothAt x)
  obtain ⟨p,rfl⟩ := h
  have c := ((z ≫ f).smoothAt p).exists_coord_closed (f.smoothAt _)
  rw [d, Hom.rdim_of_etale, Nat.sub_zero] at c
  obtain ⟨t,ht,eq⟩ := c
  refine .of_coord (fun _ => hz.fg.fgAt _) ht (e := fun _ => 0) ?_ ?_
  · exact fun _ _ _ => Subsingleton.elim ..
  · intro j
    simpa [Set.range_unique] using eq

theorem source [Resolution] {U : SchFT ℂ} [Smooth U.π] [IsAffine U.X]
    (dim : ∀ y, U.π.rdim y = 1)
    {I : Type} [Finite I] (u : I → (base (Sp ℂ) ⟶ U)) (inj : Injective u) :
    Source (U.markCell u) := by
  obtain ⟨Z,rfl,-⟩ := SnPair.compactify_affine U
  have hc : IsClosedImmersion (markMap u).hom := closed_mark_field inj
  have he : Etale ((markMap u).hom ≫ Z.U.π) := by
    rw [(markMap u).over]
    infer_instance
  let a : SnPair.compact (markObj (Sp ℂ) I) ⟶ Z :=
    ⟨markMap u ≫ Z.j, markMap u, (Category.id_comp _).symm⟩
  exact Or.inr ⟨Z,_,a,hc,point_cartier Z.U.π dim (markMap u).hom,rfl⟩

theorem geometric [Resolution] (jou : TopAffine.WeakJouanolou) (slice : WeakLefschetz.Slice)
    {G : AGp (Sp ℂ)} (d : G.SemiData) (x : G.ratPt) :
    ∃ (U : SchFT ℂ) (u : Option (Fin 1) → (base (Sp ℂ) ⟶ U))
      (g : U.markCell u ⟶ (marked d x).cell),
      Smooth U.π ∧ (∀ y, U.π.rdim y = 1) ∧ IsAffine U.X ∧
      Injective u ∧ Source (U.markCell u) ∧ Injective (pullB q ℚ 1 g) := by
  have := d.good.smooth
  have := d.qp
  have : PathConnectedSpace (G.alg.pt q) := d.good.pathConnected q
  obtain ⟨U,u,f,sm,dim,conn,aff,inj,hf,hb⟩ :=
    curveSlice jou slice G.alg (marked d x).markers
  let g := markCellMap (x := u) (y := (marked d x).markers) f id hf
  exact ⟨U,u,g,sm,dim,aff,inj,source dim u inj,
    injective_pull_mark q ℚ (markMap u) (markMap_square f id hf) rfl surjective_id hb⟩

end Curve

open MumfordTate

/-- A single geometric degree-one source with two distinct markings suffices
at every complex point. The quotient uses the dual of relative cohomology. -/
theorem marked_curve [Geo.Mixed] [Resolution] [Geo.Extraction] [ArchTheory]
    (jou : TopAffine.WeakJouanolou) (slice : WeakLefschetz.Slice)
    {G : AGp (Sp ℂ)} (d : G.SemiData) (v : LieG G) :
    ∃ (U : SchFT ℂ) (u : Option (Fin 1) → (base (Sp ℂ) ⟶ U))
      (l : ℕ) (b : (U.markCell u).BBasis σC 1 (Fin l)),
      Smooth U.π ∧ (∀ y, U.π.rdim y = 1) ∧ IsAffine U.X ∧
      Injective u ∧ Source (U.markCell u) ∧
      ((data d).homology.markedMHS v).Subquotient (Frames.ofB b).mhs.dual := by
  have hv : G.exp q v = G.exp q v := rfl
  obtain ⟨U,u,g,sm,dim,aff,inj,src,hg⟩ := Curve.geometric jou slice d (G.exp q v)
  let b := (U.markCell u).finBBasis σC 1
  refine ⟨U,u,_,b,sm,dim,aff,inj,src,?_⟩
  apply fromSubquotient d hv (Frames.ofB b).gsys_hasMHS.dual
  exact (RSys.Subquotient.of_mono (isHom_gsys_pull σC g (cellBasis d hv) b)
    ((LinearMap.injective_toMatrixOver_mulVec ..).mpr hg)).dual

end JSP1045.BettiFrame
#print axioms JSP1045.BettiFrame.marked_curve
