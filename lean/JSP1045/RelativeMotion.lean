import JSP1045.BaseSection
import JSP1045.Propagate

/-! An analytic section through a single regular patch allows the vertical
test at a dense set of points to determine the entire Zariski closure. -/
noncomputable section
namespace JSP1045
open Filter Topology Module Set
open OAI.NumberTheory.Transcendence.Analytic
open OAI.AlgebraicGeometry.ZilberPink.AG
open OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

variable {ι κ : Type} [Fintype ι] [Fintype κ]
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]

def SplitAt (b : (κ → ℂ) →L[ℂ] B) (Z : Set (κ → ℂ)) (x : κ → ℂ) : Prop :=
  ∃ s : B → κ → ℂ, AnalyticAt ℂ s (b x) ∧ s (b x) = x ∧
    ∀ᶠ t in 𝓝 (b x), s t ∈ Z ∧ b (s t) = t

variable {a : ι → ℂ} {f : (ι → ℂ) → κ → ℂ} {g : (κ → ℂ) → ι → ℂ}
    {Z D : Set (κ → ℂ)} {U : Set (ι → ℂ)} {x : κ → ℂ}

theorem relative_motion (b : (κ → ℂ) →L[ℂ] B) {P : Prop}
    (hi : ZI Z) (cz : ZC Z) (hx : x ∈ Z)
    (ho : IsOpen U) (hc : IsConnected U) (ha : a ∈ U) (hf : AnalyticOnNhd ℂ f U)
    (hg : AnalyticAt ℂ g x) (eg : g x = a) (lift : ∀ᶠ z in 𝓝[Z] x, f (g z) = z)
    (dense : ∀ᶠ z in 𝓝[Z] x, z ∈ closure D) (sub : D ⊆ Z)
    (split : ∀ z ∈ D, SplitAt b Z z)
    (test : ∀ z ∈ D, g z ∈ U → f (g z) = z →
      (∀ S ∈ 𝓝 (g z), f '' S ∈ 𝓝[Z] z) →
      Function.Surjective (fderiv ℂ (b ∘ f) (g z)) →
      finrank ℂ (fderiv ℂ f a).range ≤ finrank ℂ (fderiv ℂ f (g z)).range →
      (∀ᶠ t in 𝓝 (g z), b (f t) = b z → f t ∈ Z) ∧ P) :
    zcl (f '' U) = Z ∧ P := by
  have small : Z ⊆ zcl (f '' U) := by
    apply subset_zcl_of_germ hi cz.zk hx
    have ne : ∀ᶠ y in 𝓝 x, g y ∈ U := hg.continuousAt (ho.mem_nhds (eg.symm ▸ ha))
    filter_upwards [lift,ne.filter_mono nhdsWithin_le_nhds] with y hy h
    exact ⟨_,h,hy⟩
  have gt : Tendsto g (𝓝 x) (𝓝 a) := by simpa only [eg] using hg.continuousAt.tendsto
  have near := (eventually_nhdsWithin_iff.mp lift).eventually_nhds
  have Hd := eventually_nhdsWithin_iff.mp dense
  obtain ⟨W,hW,ow,hxW⟩ := mem_nhds_iff.mp
    ((hg.eventually_analyticAt.and near).and ((gt.eventually
      ((ho.eventually_mem ha).and (eventually_finrank_fderiv_ge (hf a ha)))).and Hd))
  let D' := D ∩ W
  have regular (z) (hz : z ∈ D') : ∀ᶠ y in 𝓝[Z] z, f (g y) = y :=
    eventually_nhdsWithin_iff.mpr (hW hz.2).1.2
  have result (z) (hz : z ∈ D') :
      (∀ᶠ t in 𝓝 (g z), b (f t) = b (f (g z)) → f t ∈ Z) ∧ P := by
    have az := (hW hz.2).1.1
    have hzU := (hW hz.2).2.1.1
    have inv := regular z hz
    have e := inv.self_of_nhdsWithin (sub hz.1)
    obtain ⟨s,hs,eq,st⟩ := split z hz.1
    have surj := section_surj (hf _ hzU) az inv hs eq st
    rw [e]
    apply test z hz.1 hzU e _ surj (hW hz.2).2.1.2
    intro S hS
    filter_upwards [inv,mem_nhdsWithin_of_mem_nhds (az.continuousAt.preimage_mem_nhds hS)]
      with y hy h
    exact ⟨_,h,hy⟩
  have close (z) (hz : z ∈ W) (hz' : z ∈ Z) : z ∈ closure D' := by
    rw [mem_closure_iff_frequently]
    exact (mem_closure_iff_frequently.mp ((hW hz).2.2 hz')).and_eventually (ow.eventually_mem hz)
  obtain ⟨z,hz⟩ := (mem_closure_iff_frequently.mp (close x hxW hx)).exists
  have az := (hW hz.2).1.1
  have hzU := (hW hz.2).2.1.1
  have inv := regular z hz
  obtain ⟨s,hs,eq,st⟩ := split z hz.1
  have surj := section_surj (hf _ hzU) az inv hs eq st
  have hb : AnalyticAt ℂ (b ∘ f) (g z) := (b.analyticAt _).comp (hf _ hzU)
  have de : ∀ᶠ y in 𝓝[Z] z, y ∈ closure D' := eventually_nhdsWithin_iff.mpr
    ((ow.eventually_mem hz.2).mono fun y hy => close y hy)
  have localZ : f ⁻¹' Z ∈ 𝓝 (g z) := by
    apply propagate_fibre_germs hb (full_rank_near hb surj) (hf _ hzU) cz (g '' D')
    · exact section_dense (hf _ hzU) az (sub hz.1) inv hs eq st de
        (inter_subset_left.trans sub)
    · rintro _ ⟨t,ht,rfl⟩
      exact (result t ht).1
  have big := zcl_image_subset_nhds ho hc (fun t ht => holAt_iff.mpr (hf t ht)) _ hzU _ localZ
  exact ⟨Subset.antisymm (big.trans (zcl_minimal (image_preimage_subset f Z) cz)) small,
    (result z hz).2⟩

end JSP1045
