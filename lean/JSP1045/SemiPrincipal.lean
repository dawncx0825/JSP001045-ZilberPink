import JSP1045.SectionBound
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.EtaleMap
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Shrinking
import OAI.NumberTheory.Transcendence.Geo.An.SolDense

/-! One-sided moderate growth on any principal restriction suffices
for the global semialgebraic estimate on a sound frame. -/
noncomputable section
namespace JSP1045.PanelGrowth

open Set _root_.Topology Filter Matrix
open OAI.NumberTheory.Transcendence Geo
open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi.GrowthData Coefficients PurePeriod

variable {H J : Hall} {V : Set H.Pt} {n : Type} [DecidableEq n] [Fintype n]
    {X : Panel 2 H n} {f : Pass J H}

theorem Upper.maj {P : H.Mark → GL n ℂ} (hu : Upper P)
    {U : Set H.Pt} (su : SA univ (· ∈ U)) (x : C(U,H.Mark)) (hx : H.loc ∘ x = Subtype.val)
    (i j) : Maj (fun t => (P (x t)).val i j) := by
  have : SASpace univ H.Pt := SASpace.of_embedding (bar_sa H) (bar_emb H).isEmbedding
  have := SASpace.subtype su
  have sa : SA univ (H.loc ∘ x) := by rw [hx]; exact SA.self.val
  let b : Growth U := ⟨pressure H ∘ Subtype.val,fun z => pressure_two H _⟩
  have e (z : U) : H.loc (x z) = z.val := congrFun hx z
  have bound : Soft ⊤ b.base (bar H ∘ H.loc ∘ x) := by
    apply Soft.self.mono_norm
    exact .of_forall fun z => by
      simp only [Function.comp_apply,e]
      exact (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2)).trans (Real.le_norm_self _)
  have hb : b.marks x := fun a => Growth.bound_iff_soft.mpr (Mild.val ⟨sa,bound⟩ a)
  obtain ⟨k,hk⟩ := hu x x.continuous (air_iff.mp sa) b hb i j
  have sb : SA univ b.base := (pressure_sa H).comp SA.self.val
  exact ⟨fun t => b.base t ^ k,by sadef,hk⟩

theorem Upper.principal_piece (hv : X.Sound) (hf : f.Principal)
    (hu : Upper (X.pull f).P) :
    PieceBound H (range f.toHom.pt) (frameSize X.P) := by
  have : SA.QE := @Effective.DNF.assemblyStepQE Effective.EffQE.assemblyStep
  have := SATopology.assemblyStep
  have : SASpace univ J.Pt := SASpace.of_embedding (bar_sa J) (bar_emb J).isEmbedding
  have : SASpace univ H.Pt := SASpace.of_embedding (bar_sa H) (bar_emb H).isEmbedding
  let V := range f.toHom.pt
  have sf : SA univ f.toHom.pt := air_iff.mpr fun a => air_iff.mp SA.self (f.ψ a)
  have sv := sf.range
  have : SASpace univ V := SASpace.subtype sv
  let e : J.Pt ≃ₜ V :=
    ((f.toHom.offingPt hf.etale).isOpenEmbedding_of_injective hf.pt_injective).isEmbedding.toHomeomorph
  have se : SA univ e.symm := SA.equiv_symm (e := e.toEquiv) (SA.subtype_iff.mpr sf)
  obtain ⟨m,W,h⟩ := SATopology.exists_good_cover univ J.Pt
  let U (i : Fin m) := {z : H.Pt | ∃ hz : z ∈ V, e.symm ⟨z,hz⟩ ∈ W i}
  have su (i) : SA univ (· ∈ U i) := SA.exists_proof sv ((h.sa i).comp se)
  refine PieceBound.cover su (fun z hz => ?_) (fun i => ?_)
  · obtain ⟨i,hi⟩ := h.cover (e.symm ⟨z,hz⟩)
    exact ⟨i,hz,hi⟩
  · let w : U i → V := fun z => ⟨z.val,z.prop.choose⟩
    let u : U i → W i := fun z => ⟨e.symm (w z),z.prop.choose_spec⟩
    have cu : Continuous u := (e.symm.continuous.comp
      (continuous_subtype_val.subtype_mk _)).subtype_mk _
    have sa : SA univ u := SA.subtype_iff.mpr
      (se.comp (SA.subtype_iff.mpr SA.self.val))
    rcases (W i).eq_empty_or_nonempty with empty | ne
    · refine ⟨fun _ => 0,by sadef,fun _ => le_rfl,?_⟩
      intro S _ _ _ x cx sx hx
      exact ⟨0,le_rfl,fun t => False.elim
        ((Set.Nonempty.ne_empty (s := W i) ⟨_,(u ⟨_,hx t⟩).prop⟩) empty)⟩
    have := (h.isOpen i).locallyPathConnectedSpace
    have := (h.contractible i ne).space
    obtain ⟨y,hy⟩ := ne
    obtain ⟨s,hs⟩ := J.surjective y
    obtain ⟨a,⟨-,ha⟩,-⟩ := J.covering.existsUnique_continuousMap_lifts
      ⟨Subtype.val,continuous_subtype_val⟩ (⟨y,hy⟩ : W i) s hs
    refine piece_section hv (f.lift ∘ a ∘ u) (f.lift.continuous.comp (a.continuous.comp cu))
      (fun z => ?_) (fun j k => ?_)
    · simp only [Function.comp_apply,f.loc_lift]
      rw [show J.loc (a (u z)) = (u z).val from congrFun ha _]
      exact congrArg Subtype.val (e.apply_symm_apply (w z))
    · obtain ⟨g,sg,hg⟩ := hu.maj (h.sa i) a ha j k
      exact ⟨g ∘ u,sg.comp sa,fun z => hg (u z)⟩

theorem Upper.principal_semi (hv : X.Sound) (hf : f.Principal)
    (hu : Upper (X.pull f).P) : SemiBound H (frameSize X.P) := by
  obtain ⟨I,_,b,K,m⟩ := frame_motion hv
  refine m.of_dense ?_ ?_ (hu.principal_piece hv hf)
  · have : SASpace univ J.Pt := SASpace.of_embedding (bar_sa J) (bar_emb J).isEmbedding
    have : SASpace univ H.Pt := SASpace.of_embedding (bar_sa H) (bar_emb H).isEmbedding
    exact (show SA univ f.toHom.pt from air_iff.mpr fun a => air_iff.mp SA.self (f.ψ a)).range
  · obtain ⟨r,h⟩ := hf
    rw [h.range_pt]
    exact Sol.dense_nonvanishing _ h.ne

end JSP1045.PanelGrowth
#print axioms JSP1045.PanelGrowth.Upper.principal_semi
