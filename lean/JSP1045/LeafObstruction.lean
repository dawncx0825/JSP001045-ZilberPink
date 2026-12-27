import JSP1045.AxMotion
import JSP1045.RankComparison

/-! Rigidity of analytic leaves meeting a maximal atypical component.
The orbit group need only contain the Mumford–Tate groups on the motion
and at one marked point. No algebraicity hypothesis on a Hodge locus is used. -/
noncomputable section
namespace JSP1045
open AlgebraicGeometry Set Module Matrix
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.Groups OAI.NumberTheory.Transcendence.GeometricPeriods
open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.AG
open OAI.AlgebraicGeometry.ZilberPink.Period

variable {G : AGp (Sp ℂ)} (d : G.SemiData)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedSpace ℝ E] [Plots E] [IsHolModel E]
variable {U : Set E} {u : E → LieG G} {a : E} {Z W Y : Set (Points d)}
variable {N : Subgroup (GL (Option (BettiFrame.Index G)) ℂ)} {w : LieG G}

theorem leaf_bounds (ho : IsOpen U) (hc : IsConnected U)
    (ha : ∀ s ∈ U, AnalyticAt ℂ u s) (hz : zcl ((expG d ∘ u) '' U) = Z) (ha' : a ∈ U)
    (hw : expG d w ∈ W) (sub : W ⊆ Z)
    (hn : ((BettiFrame.data d).homology.markedMHS w).mt ≤ N) (hm : ∀ s ∈ U, ((BettiFrame.data d).homology.markedMHS (u s)).mt ≤ N) :
    finrank ℂ (fderiv ℂ u a).range ≤ dimZ Z ∧
    finrank ℂ (fderiv ℂ u a).range + cosetDim d Z + markRank d (expG d w) ≤
      dimZ Z + cosetDim d W + orbitRank (tangent N) ((BettiFrame.data d).homology.markedMHS w).F := by
  obtain ⟨_,⟨H,hh,hk,t,ht,rfl⟩,hs,dim⟩ := cosetDim_attained d W
  rw [dim_translate] at dim
  obtain ⟨L,hl,he,hd⟩ := lie_image d H hh (connected_subgroup_zi d H hh hk)
  obtain ⟨S,hS⟩ := subgroup_periods d H hh hk L hl he hd
  obtain ⟨b,hb,eb⟩ := (BettiFrame.data d).homology.torsion_coset_log d (BettiFrame.rationalPeriods d) hl ht (hs hw)
  obtain ⟨e,K,hf,hp,hK,hq,ht'⟩ := hS.mark_lift hb eb
  let v : Option U → LieG G := fun i => i.elim w (fun s => u s.val)
  have h : ∀ i, ((BettiFrame.data d).homology.markedMHS (v i)).mt ≤ N := by
    rintro (_|s)
    · exact hn
    · exact hm _ s.prop
  let R := Submodule.span ℂ (range fun i => L.mkQ (v i - w))
  have br : finrank ℂ R + mtRank ((BettiFrame.data d).homology.markedMHS w) ≤ orbitRank (tangent N) ((BettiFrame.data d).homology.markedMHS w).F :=
    (BettiFrame.data d).homology.span_add_mtRank_le (u := v) (w := none) h hf hp hK hq ht'
  rw [(BettiFrame.data d).homology.rank_exp d (BettiFrame.rationalPeriods d)] at br
  have bound := finrank_preimage_le L R
  obtain ⟨low,high⟩ := ax_motion_bounds d ho hc ha hz ha' H hh hk ht w (sub hw) (hs hw)
    (R.comap L.mkQ) (by
      intro x hx
      obtain ⟨v',hv',eq⟩ := hl x hx
      refine ⟨v',?_,eq⟩
      change L.mkQ v' ∈ R
      rw [show L.mkQ v' = 0 from (Submodule.Quotient.mk_eq_zero L).mpr hv']
      exact R.zero_mem) (by
      intro s hsu
      exact Submodule.subset_span (show L.mkQ (u s - w) ∈ range (fun i => L.mkQ (v i - w)) from ⟨some ⟨s,hsu⟩,rfl⟩))
  refine ⟨low,?_⟩
  unfold markRank
  omega


theorem leaf_rigid (ho : IsOpen U) (hc : IsConnected U)
    (ha : ∀ s ∈ U, AnalyticAt ℂ u s) (hz : zcl ((expG d ∘ u) '' U) = Z) (ha' : a ∈ U)
    (hw : expG d w ∈ W) (sub : W ⊆ Z)
    (hn : ((BettiFrame.data d).homology.markedMHS w).mt ≤ N)
    (hm : ∀ s ∈ U, ((BettiFrame.data d).homology.markedMHS (u s)).mt ≤ N)
    (cy : ZC Y) (zy : Z ⊆ Y) (maxi : Maximal (Atypical (torsionCoset d) Y) W)
    (gain : dimZ W + orbitRank (tangent N) ((BettiFrame.data d).homology.markedMHS w).F ≤
      finrank ℂ (fderiv ℂ u a).range + markRank d (expG d w)) :
    Z = W ∧ orbitRank (tangent N) ((BettiFrame.data d).homology.markedMHS w).F ≤
      markRank d (expG d w) := by
  obtain ⟨low,high⟩ := leaf_bounds d ho hc ha hz ha' hw sub hn hm
  have eq : Z = W := by
    by_contra ne
    have cz : ZC Z := hz ▸ zc_zcl
    have lt := (maximal_coset_optimal d cy maxi).lt Z (motion_zi d ho hc ha hz)
      (by rw [cz.zcl_eq,inter_eq_left.mpr zy]) (sub.ssubset_of_ne (Ne.symm ne))
    omega
  rw [eq] at low
  exact ⟨eq,by omega⟩

end JSP1045
