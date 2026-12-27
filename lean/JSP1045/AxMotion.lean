import JSP1045.AxPatch
import JSP1045.DenseHull
import JSP1045.MotionDensity

/-! Bound the special closure of a connected analytic motion by the
dimension of a linear space of logarithms and the rank at a single point. -/
noncomputable section
namespace JSP1045
open AlgebraicGeometry Set Filter Topology Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.AG
variable {G : AGp (Sp ℂ)} (d : G.SemiData)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedSpace ℝ E] [Plots E] [IsHolModel E]
variable {U : Set E} {u : E → LieG G} {a : E} {Z : Set (Points d)}

theorem motion_zi (ho : IsOpen U) (hc : IsConnected U)
    (ha : ∀ s ∈ U, AnalyticAt ℂ u s) (hz : zcl ((expG d ∘ u) '' U) = Z) : ZI Z := by
  rw [← hz]
  apply zi_zcl.mpr
  exact zi_hol_image ho hc (fun s hs => (exp_iso d (u s)).holAt.comp (holAt_iff.mpr (ha s hs)))

theorem ax_motion_bounds (ho : IsOpen U) (hc : IsConnected U)
    (ha : ∀ s ∈ U, AnalyticAt ℂ u s) (hz : zcl ((expG d ∘ u) '' U) = Z) (ha' : a ∈ U)
    (H : AddSubgroup (Points d)) (hh : ZC (H : Set (Points d)))
    (hk : @IsConnected _ (zar (Points d)) (H : Set (Points d)))
    {t : Points d} (ht : ∃ n : ℕ, 0 < n ∧ n • t = 0)
    (w : LieG G) (hw : expG d w ∈ Z) (hw' : expG d w ∈ (fun x => x + t) '' (H : Set (Points d)))
    (D : Submodule ℂ (LieG G)) (hH : ∀ x ∈ H, ∃ v ∈ D, expG d v = x)
    (hD : ∀ s ∈ U, u s - w ∈ D) :
    finrank ℂ (fderiv ℂ u a).range ≤ dimZ Z ∧
    finrank ℂ (fderiv ℂ u a).range + cosetDim d Z ≤ dimZ Z + finrank ℂ D := by
  have hi := motion_zi d ho hc ha hz
  have cz : ZC Z := hz ▸ zc_zcl
  have hf : ∀ s ∈ U, HolAt (expG d ∘ u) s :=
    fun s hs => (exp_iso d (u s)).holAt.comp (holAt_iff.mpr (ha s hs))
  obtain ⟨V,sub,ov,av⟩ := mem_nhds_iff.mp
    ((ho.eventually_mem ha').and (eventually_finrank_fderiv_ge (ha a ha')))
  obtain ⟨B,S,le,dim,sz,sk,sd,ss⟩ := ax_patch d D w hi cz ov ⟨a,av⟩
    (fun s hs => ha s (sub hs).1)
    (fun s hs => hz.subset (subset_zcl (mem_image_of_mem _ (sub hs).1)))
    (fun s hs N hn => hz.symm.subset.trans (zcl_image_subset_nhds ho hc hf s (sub hs).1 N hn))
    (fun _ hs => (sub hs).2) (fun s hs => hD s (sub hs).1)
  have bound := cosetDim_le_dense_exp d H hi cz sz sk sd hh hk ht hw hw' B (by
    intro x hx
    obtain ⟨v,hv,e⟩ := hH x hx
    exact ⟨v,le hv,e⟩) ss
  refine ⟨?_,le_trans (Nat.add_le_add_left bound _) dim⟩
  have mono := Submodule.finrank_mono le
  omega

end JSP1045
