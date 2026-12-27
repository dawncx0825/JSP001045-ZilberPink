import OAI.AlgebraicGeometry.ZilberPink.AG.HolDim
import OAI.AlgebraicGeometry.ZilberPink.AG.MoreImm
import OAI.AlgebraicGeometry.ZilberPink.AG.Generic
import OAI.NumberTheory.Transcendence.Shared.AnalyticSard

/-! Unlike an equality from a parametrization, the upper bound here only needs
containment. In particular an exponential image need not be algebraic. -/
noncomputable section
namespace JSP1045
open AlgebraicGeometry Set Module Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.AG
variable {X Y : Type} [Var X] [Var Y]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedSpace ℝ E] [Plots E] [IsHolModel E]
variable {ι : Type} [Countable ι]

/-- A chart in an immersed smooth variety cannot be covered by countably many
smaller-dimensional holomorphic images in the ambient variety. -/
theorem chart_le_cover {n : ℕ} {x : X} (hd : HasDim x n)
    {j : X → Y} (hj : HolImmersionAt j x)
    (f : ι → E → Y) (hf : ∀ i v, HolAt (f i) v)
    (cover : ∀ y, ∃ i v, f i v = j y) :
    n ≤ finrank ℂ E := by
  classical
  obtain ⟨e,he⟩ := hd
  obtain ⟨r,hr,er⟩ := hj.exists_retract
  let t (i : ι) := e ∘ r ∘ f i
  have good : ∀ᶠ y in 𝓝 x, HolAt r (j y) ∧ r (j y) = y ∧ y ∈ e.source :=
    (hj.holAt.continuousAt.tendsto.eventually hr.eventually).and
      (er.and (e.open_source.eventually_mem he))
  have tgt : ∀ᶠ b in 𝓝 (e x), HolAt r (j (e.symm b)) ∧
      r (j (e.symm b)) = e.symm b ∧ e.symm b ∈ e.source := by
    have h := (e.symm.regAt (e.map_source he)).continuousAt.tendsto
    rw [e.left_inv he] at h
    exact h.eventually good
  obtain ⟨U,hU,op,mem⟩ := mem_nhds_iff.mp (tgt.and (e.open_target.eventually_mem (e.map_source he)))
  by_contra! small
  have bad := isMeagre_iUnion (fun i => AnalyticSard.meagre (𝕜 := ℂ) (t i))
  apply not_isMeagre_of_isOpen op ⟨_,mem⟩
  refine bad.mono ?_
  intro b hb
  obtain ⟨⟨h₁,h₂,h₃⟩,h₄⟩ := hU hb
  obtain ⟨i,v,hv⟩ := cover (e.symm b)
  refine mem_iUnion.mpr ⟨i,v,⟨?_,?_⟩,?_⟩
  · have hr' : HolAt r (f i v) := hv.symm ▸ h₁
    have he' : HolAt e (r (f i v)) := by rw [hv,h₂]; exact e.regAt h₃
    exact holAt_iff.mp (he'.comp (f := r ∘ f i) (hr'.comp (hf i v)))
  · intro surj
    have h := LinearMap.finrank_le_finrank_of_surjective (f := (fderiv ℂ (t i) v).toLinearMap) surj
    exact small.not_ge (by simpa [Cn] using h)
  · simp only [t, Function.comp_apply, hv, h₂, e.right_inv h₄]

theorem dim_le_cover {S : Set X} (hi : ZI S) (hc : ZK S)
    (f : ι → E → X) (hf : ∀ i v, HolAt (f i) v)
    (cover : ∀ y ∈ S, ∃ i v, f i v = y) : dimZ S ≤ finrank ℂ E := by
  obtain ⟨u,hu,nu,sub⟩ := hi.exists_open hc
  let V := zcl S ∩ u
  have hv : Fact (ZLC V) := ⟨zc_zcl.zlc.inter hu.zlc⟩
  have nv : V.Nonempty := nu.mono (inter_subset_inter_left _ subset_zcl)
  have := nv.to_subtype
  let W := {x : V | SmoothPt x}
  have hw : ZO W := zo_smoothPt
  have wf : Fact (ZLC W) := ⟨hw.zlc⟩
  have nw : W.Nonempty := dense_smoothPt.nonempty
  have iw : ZI (univ : Set W) := by
    have iv : ZI (univ : Set V) := zi_univ_subtype.mpr (hi.zcl.inter hu nv)
    apply zi_univ_subtype.mpr
    simpa using iv.inter hw (by simpa using nw)
  have sw : Smooth (model W).π := hw.smooth_iff.mpr (fun _ h => h)
  let j : W → X := fun y => y.val.val
  have hj : Imm j := imm_val.comp imm_val
  obtain ⟨a,ha⟩ := (show W.Nonempty from nw)
  let x : W := ⟨a,ha⟩
  have hd := (smooth_iff.mp sw x).hasDim iw
  have hwDim : dimZ W = dimZ (univ : Set V) := by
    have iv : ZI (univ : Set V) := zi_univ_subtype.mpr (hi.zcl.inter hu nv)
    simpa using iv.dimZ_inter hw (by simp only [univ_inter]; exact ⟨a,ha⟩)
  have hvDim : dimZ V = dimZ S := (hi.zcl.dimZ_inter hu nv).trans dimZ_zcl
  rw [dimZ_subtype,hwDim,dimZ_subtype,hvDim] at hd
  exact chart_le_cover hd ((hj.holEmbedding sw).holImmersion x) f hf
    (fun y => cover _ (sub y.val.property))

end JSP1045
