import JSP1045.LeafChart
import JSP1045.MarkQuotient
import JSP1045.RankComparison

/-! Rigidity for a marked quotient. Rigidity of analytic leaves meeting a maximal atypical component.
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
variable {n : Type} [Fintype n] [DecidableEq n] {N : Subgroup (GL n ℂ)} {w : LieG G}
variable {X : MHS n} {M : E → MHS n} {A : Matrix (Option (BettiFrame.Index G)) n ℂ}

theorem quotient_leaf_bounds (ho : IsOpen U) (hc : IsConnected U)
    (ha : ∀ s ∈ U, AnalyticAt ℂ u s) (hz : zcl ((expG d ∘ u) '' U) = Z) (ha' : a ∈ U)
    (hw : expG d w ∈ W) (sub : W ⊆ Z)
    (surj : Function.Surjective A.mulVecLin)
    (hx : X.IsHom ((BettiFrame.data d).homology.markedMHS w) A)
    (hfib : ∀ s ∈ U, (M s).IsHom ((BettiFrame.data d).homology.markedMHS (u s)) A)
    (hn : X.mt ≤ N) (hm : ∀ s ∈ U, (M s).mt ≤ N) :
    finrank ℂ (fderiv ℂ u a).range ≤ dimZ Z ∧
    finrank ℂ (fderiv ℂ u a).range + cosetDim d Z + mtRank X ≤
      dimZ Z + cosetDim d W + orbitRank (tangent N) X.F := by
  obtain ⟨_,⟨H,hh,hk,t,ht,rfl⟩,hs,dim⟩ := cosetDim_attained d W
  rw [dim_translate] at dim
  obtain ⟨L,hl,he,hd⟩ := lie_image d H hh (connected_subgroup_zi d H hh hk)
  obtain ⟨S,hS⟩ := subgroup_periods d H hh hk L hl he hd
  obtain ⟨b,hb,eb⟩ := (BettiFrame.data d).homology.torsion_coset_log d (BettiFrame.rationalPeriods d) hl ht (hs hw)
  obtain ⟨e,K,hf,hp,hK,hq,ht'⟩ := hS.mark_lift hb eb
  let v : Option U → LieG G := fun i => i.elim w (fun s => u s.val)
  let M' : Option U → MHS n := fun i => i.elim X (fun s => M s.val)
  have proj : ∀ i, (M' i).IsHom ((BettiFrame.data d).homology.markedMHS (v i)) A := by
    rintro (_|s)
    · exact hx
    · exact hfib _ s.prop
  have h : ∀ i, (M' i).mt ≤ N := by
    rintro (_|s)
    · exact hn
    · exact hm _ s.prop
  let R := Submodule.span ℂ (range fun i => L.mkQ (v i - w))
  have br : finrank ℂ R + mtRank X ≤ orbitRank (tangent N) X.F :=
    (BettiFrame.data d).homology.quotient_bound (u := v) (M := M') (w := none)
      A proj surj h hf hp hK hq ht'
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
  omega


theorem quotient_leaf_rigid (ho : IsOpen U) (hc : IsConnected U)
    (ha : ∀ s ∈ U, AnalyticAt ℂ u s) (hz : zcl ((expG d ∘ u) '' U) = Z) (ha' : a ∈ U)
    (hw : expG d w ∈ W) (sub : W ⊆ Z)
    (surj : Function.Surjective A.mulVecLin)
    (hx : X.IsHom ((BettiFrame.data d).homology.markedMHS w) A)
    (hfib : ∀ s ∈ U, (M s).IsHom ((BettiFrame.data d).homology.markedMHS (u s)) A)
    (hn : X.mt ≤ N) (hm : ∀ s ∈ U, (M s).mt ≤ N)
    (cy : ZC Y) (zy : Z ⊆ Y) (maxi : Maximal (Atypical (torsionCoset d) Y) W)
    (gain : dimZ W + orbitRank (tangent N) X.F ≤
      finrank ℂ (fderiv ℂ u a).range + mtRank X) :
    Z = W ∧ orbitRank (tangent N) X.F ≤
      mtRank X := by
  obtain ⟨low,high⟩ := quotient_leaf_bounds d ho hc ha hz ha' hw sub surj hx hfib hn hm
  have eq : Z = W := by
    by_contra ne
    have cz : ZC Z := hz ▸ zc_zcl
    have lt := (maximal_coset_optimal d cy maxi).lt Z (motion_zi d ho hc ha hz)
      (by rw [cz.zcl_eq,inter_eq_left.mpr zy]) (sub.ssubset_of_ne (Ne.symm ne))
    omega
  rw [eq] at low
  exact ⟨eq,by omega⟩

variable {κ : Type} [Fintype κ] {V W₀ : Set (κ → ℂ)} [Fact (ZLC V)]
    {j : (κ → ℂ) → Points d} {f : E → κ → ℂ}

/-- Pull back rigidity to the affine model, assuming the rank comparison
at the chosen point. This version does not require the model to be smooth. -/
theorem quotient_chart_of_rank (hj : Imm (V.domRestrict j))
    (cw : ZC W₀) (wv : W₀ ⊆ V) (dw : zcl (j '' W₀) = W)
    (ho : IsOpen U) (hc : IsConnected U) (ha : a ∈ U)
    (hu : ∀ s ∈ U, AnalyticAt ℂ u s) (hv : MapsTo f U V) (hy : MapsTo (j ∘ f) U Y)
    (he : ∀ s ∈ U, expG d (u s) = j (f s)) (sub : W₀ ⊆ zcl (f '' U))
    (hw : expG d w ∈ W)
    (surj : Function.Surjective A.mulVecLin)
    (hx : X.IsHom ((BettiFrame.data d).homology.markedMHS w) A)
    (hfib : ∀ s ∈ U, (M s).IsHom ((BettiFrame.data d).homology.markedMHS (u s)) A)
    (hn : X.mt ≤ N) (hm : ∀ s ∈ U, (M s).mt ≤ N)
    (cy : ZC Y) (maxi : Maximal (Atypical (torsionCoset d) Y) W)
    (hrk : finrank ℂ (fderiv ℂ f a).range ≤ finrank ℂ (fderiv ℂ u a).range)
    (gain : dimZ W₀ + orbitRank (tangent N) X.F ≤
      finrank ℂ (fderiv ℂ f a).range + mtRank X) :
    zcl (f '' U) = W₀ ∧ orbitRank (tangent N) X.F ≤
      mtRank X := by
  have eq : (expG d ∘ u) '' U = j '' (f '' U) :=
    (image_congr (show EqOn (expG d ∘ u) (j ∘ f) U from fun s hs => he s hs)).trans
      (image_comp j f U)
  have hsub : W ⊆ zcl (j '' (f '' U)) := dw.symm.subset.trans
    (chart_zcl_mono hj hv.image_subset wv sub)
  have hzy : zcl (j '' (f '' U)) ⊆ Y :=
    zcl_minimal (by rw [← image_comp]; exact hy.image_subset) cy
  have hd : dimZ W = dimZ W₀ := by rw [← dw, chart_dimZ hj wv]
  obtain ⟨hz,hbound⟩ := quotient_leaf_rigid d ho hc hu (congrArg zcl eq) ha hw hsub surj hx hfib hn hm cy hzy maxi
    (by rw [hd]; exact gain.trans (Nat.add_le_add_right hrk _))
  refine ⟨Subset.antisymm (zcl_minimal ?_ cw) sub,hbound⟩
  intro b hb
  have h : j b ∈ zcl (j '' W₀) := by
    rw [dw,← hz]
    exact subset_zcl (mem_image_of_mem _ hb)
  exact cw.zcl_eq.subset ((chart_mem_zcl hj wv (hv.image_subset hb)).mp h)

end JSP1045
