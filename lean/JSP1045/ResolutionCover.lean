import JSP1045.LogLift
import OAI.NumberTheory.Transcendence.Geo.Resolution.Main
import OAI.AlgebraicGeometry.ZilberPink.AG.Projective

/-! Lifting a family on a singular subvariety to one connected smooth parameter space. -/
noncomputable section
namespace JSP1045

open CategoryTheory AlgebraicGeometry Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.GeometricPeriods
open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.AG

/-- Resolve the dense smooth locus. Projectivity makes the image closed,
so the resolution also reaches all the singular complex points. -/
theorem exists_smooth_cover {X : Type} [Var X] (hi : ZI (univ : Set X))
    (hq : IsQuasiProjective (model X).π) :
    ∃ (Y : Type) (_ : Var Y) (_ : ConnectedSpace Y) (f : Y → X),
      Smooth (model Y).π ∧ Morph f ∧ Function.Surjective f := by
  let A := model X
  have : IrreducibleSpace A.X := zi_univ_iff.mp hi
  have := LocallyOfFiniteType.isLocallyNoetherian A.π
  let U := A.π.smoothLocus
  have hd : Dense (U : Set A.X) := A.π.dense_smoothLocus_of_perfectField
  have : IsDominant U.ι := Opens.isDominant_ι hd
  have : Nonempty U := hd.nonempty.to_subtype
  have := U.ι.isOpenEmbedding.irreducibleSpace
  have := Resolution.assemblyStep
  obtain ⟨M,p,hp⟩ := Resolution.resolve U.ι A.π (by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq]
    exact top_unique fun x _ => x.prop)
  have := hp.projective
  have := IsProjective.isProper p
  have : IsDominant (M.j ≫ p) := hp.comm.symm ▸ inferInstanceAs (IsDominant U.ι)
  have := IsDominant.of_comp M.j p
  have := surjective_of_isDominant_of_isClosed_range p p.isClosedMap.isClosed_range
  have hir : IrreducibleSpace M.Y := by
    have h := (IrreducibleSpace.isIrreducible_univ U).image M.j M.j.continuous.continuousOn
    rw [image_univ, ← isIrreducible_iff_closure, M.dense.closure_range] at h
    exact (irreducibleSpace_def _).mpr h
  have : IsSFT M.π := {
    toIsSeparated := IsQuasiProjective.isSeparated _
    toLocallyOfFiniteType := IsQuasiProjective.locallyOfFiniteType _
    toQuasiCompact := IsQuasiProjective.quasiCompact }
  let T : SchFT ℂ := ⟨M.Y,M.π⟩
  have : AlgebraicGeometry.IsReduced T.X := Smooth.isReduced M.π
  let a : model (AG.Space T) ⟶ model X := ⟨p,hp.over⟩
  have hT : ZI (univ : Set (AG.Space T)) := zi_univ_iff.mpr hir
  refine ⟨AG.Space T,inferInstance,hT.connectedSpace,onPts a,
    inferInstanceAs (Smooth M.π),morph_onPts a,?_⟩
  intro x
  change x ∈ range (onPts a)
  have e := (morph_onPts a).zk_range.preimage_sch
  rw [sch_range (morph_onPts a), Morph.arrow_onPts] at e
  rw [← e]
  exact p.surjective (supp x)

variable {G : AGp (Sp ℂ)} (d : G.SemiData) {U : Set (Points d)}

theorem exists_smooth_range (hi : ZI U) (hc : ZLC U) :
    ∃ (Y : Type) (_ : Var Y) (_ : ConnectedSpace Y) (f : Y → Points d),
      Smooth (model Y).π ∧ Morph f ∧ range f = U := by
  have := AGp.GeometryTheory.assemblyStep
  have := Fact.mk hc
  have qp : IsQuasiProjective (model (Points d)).π := d.qp
  obtain ⟨Y,_,_,f,hy,hf,hs⟩ := exists_smooth_cover (zi_univ_subtype.mpr hi)
    (imm_val.quasiProjective qp)
  refine ⟨Y,inferInstance,inferInstance,Subtype.val ∘ f,hy,imm_val.morph.comp hf,?_⟩
  rw [range_comp, hs.range_eq, image_univ, Subtype.range_val]

/-- One logarithm above each point of an irreducible locally closed set
can be covered by a family having a greatest Mumford--Tate group.
The family includes any one logarithm specified beforehand. -/
theorem exists_logCover_generic (hi : ZI U) (hc : ZLC U)
    (u : LieG G) (hu : expG d u ∈ U)
    {n : Type} [Fintype n] [DecidableEq n] (P : HomologyPeriods n (LieG G)) [GenericGroup] :
    ∃ (X : Type) (v : X → LieG G) (x z : X),
      range (expG d ∘ v) = U ∧ v x = u ∧
      ∀ t, (P.markedMHS (v t)).mt ≤ (P.markedMHS (v z)).mt := by
  obtain ⟨Y,_,_,f,hy,hf,hs⟩ := exists_smooth_range d hi hc
  obtain ⟨w,hw⟩ := (show expG d u ∈ range f from hs.symm ▸ hu)
  rw [← hs]
  exact exists_logLift_generic d hy hf w u hw.symm P

end JSP1045
