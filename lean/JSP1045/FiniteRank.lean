import JSP1045.VerticalRank
import OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates.Retract

/-! Comparing derivative ranks under a map with finite fibres. -/
noncomputable section
namespace JSP1045
open Set Module Filter Topology
open OAI.AlgebraicGeometry.ZilberPink
variable {E B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
variable {ι : Type} [Fintype ι] {a : ι → ℂ} {V : Set E}
    {f : (ι → ℂ) → E} {g : (ι → ℂ) → B} {U : Set (ι → ℂ)}

theorem finite_rank_at {S : Set E} (fin : S.Finite)
    (hf : AnalyticAt ℂ f a) (hg : AnalyticAt ℂ g a)
    (fixed : ∀ᶠ x in 𝓝 a, g x = g a → f x ∈ S)
    (hr : ∀ᶠ x in 𝓝 a, finrank ℂ (fderiv ℂ g x).range = finrank ℂ (fderiv ℂ g a).range) :
    finrank ℂ (fderiv ℂ f a).range ≤ finrank ℂ (fderiv ℂ g a).range := by
  obtain ⟨r,ar,er,eq,_,tan⟩ := DegreeEstimates.level_retract hg hr
  have tr : Tendsto r (𝓝 a) (𝓝 a) := by simpa only [er] using ar.continuousAt.tendsto
  have ex : (S \ {f a})ᶜ ∈ 𝓝 (f a) :=
    (fin.sdiff.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)
  have e : f ∘ r =ᶠ[𝓝 a] fun _ => f a := by
    filter_upwards [tr.eventually fixed,eq,tr.eventually (hf.continuousAt.eventually
      (show ∀ᶠ y in 𝓝 (f a), y ∈ (S \ {f a})ᶜ from ex))] with y hy h e
    by_contra ne
    exact e ⟨hy h,ne⟩
  have der := e.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp _ (by rw [er]; exact hf.differentiableAt) ar.differentiableAt,
    er,fderiv_const_apply] at der
  have incl : (fderiv ℂ g a).ker ≤ (fderiv ℂ f a).ker := by
    intro x hx
    have h := DFunLike.congr_fun der x
    rw [ContinuousLinearMap.comp_apply,tan x hx] at h
    exact h
  have h₁ := (fderiv ℂ f a).toLinearMap.finrank_range_add_finrank_ker
  have h₂ := (fderiv ℂ g a).toLinearMap.finrank_range_add_finrank_ker
  have h₃ := Submodule.finrank_mono incl
  omega

theorem finite_rank [FiniteDimensional ℂ E] {X : Type} {j : E → X} {k : B → X}
    (fin : ∀ x, (V ∩ j ⁻¹' {x}).Finite) (ho : IsOpen U) (ha : a ∈ U)
    (hf : AnalyticAt ℂ f a) (hg : AnalyticOnNhd ℂ g U)
    (hv : MapsTo f U V) (eq : ∀ t ∈ U, k (g t) = j (f t)) :
    ∃ s ∈ U, finrank ℂ (fderiv ℂ f a).range ≤ finrank ℂ (fderiv ℂ g s).range := by
  obtain ⟨A,hA,oA,aA⟩ := mem_nhds_iff.mp
    ((ho.eventually_mem ha).and (hf.eventually_analyticAt.and (eventually_finrank_fderiv_ge hf)))
  let R := fun t => finrank ℂ (fderiv ℂ g t).range
  have bdd : BddAbove (R '' A) := ⟨finrank ℂ B,forall_mem_image.mpr fun _ _ => Submodule.finrank_le _⟩
  obtain ⟨s,hs,es⟩ := Nat.sSup_mem (image_nonempty.mpr ⟨a,aA⟩) bdd
  refine ⟨s,(hA hs).1,(hA hs).2.2.trans (finite_rank_at (fin (k (g s))) (hA hs).2.1
    (hg _ (hA hs).1) ?_ ?_)⟩
  · filter_upwards [ho.eventually_mem (hA hs).1] with t ht h
    exact ⟨hv ht,(eq t ht).symm.trans (congrArg k h)⟩
  · filter_upwards [oA.eventually_mem hs,eventually_finrank_fderiv_ge (hg _ (hA hs).1)] with t ht h
    exact h.antisymm' ((le_csSup bdd (mem_image_of_mem R ht)).trans_eq es.symm)

end JSP1045
