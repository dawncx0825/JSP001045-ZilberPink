import JSP1045.AffineInverse
import JSP1045.DetGrowth
import JSP1045.ArcUpper

/-! A single-valued squared determinant with one-sided growth on
marked charts has polynomial growth on the entire affine base. -/
noncomputable section
namespace JSP1045.PanelGrowth

open _root_.Topology Filter Set Matrix
open OAI.NumberTheory.Transcendence Geo
open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink.Coefficients
open OAI.AlgebraicGeometry.ZilberPink.PurePeriod
open OAI.AlgebraicGeometry.ZilberPink.Jacobi.GrowthData

variable {H : Hall} {n : Type} [DecidableEq n] [Fintype n]
    {P : H.Mark → GL n ℂ} {F : H.Pt → ℂ}

theorem Upper.control (hu : Upper P)
    (eq : ∀ x, F (H.loc x) = (P x).val.det ^ 2) : AffineUnit.Controlled F := by
  have : SA.QE := @Effective.DNF.assemblyStepQE Effective.EffQE.assemblyStep
  have := SATopology.assemblyStep
  have : SASpace univ H.Pt := SASpace.of_embedding (bar_sa H) (bar_emb H).isEmbedding
  obtain ⟨m,V,h⟩ := SATopology.exists_good_cover univ H.Pt
  have cost (i : Fin m) : ∀ᶠ k : ℕ in atTop, ∀ x ∈ V i, ‖F x‖ ≤ pressure H x ^ k := by
    rcases (V i).eq_empty_or_nonempty with e | ne
    · simp [e]
    have := (h.isOpen i).locallyPathConnectedSpace
    have := (h.contractible i ne).space
    have := SASpace.subtype (h.sa i)
    obtain ⟨y,hy⟩ := ne
    obtain ⟨s,hs⟩ := H.surjective y
    obtain ⟨w,⟨-,hw⟩,-⟩ := H.covering.existsUnique_continuousMap_lifts
      ⟨Subtype.val,continuous_subtype_val⟩ (⟨y,hy⟩ : V i) s hs
    have sa : SA univ (H.loc ∘ w) := by rw [hw]; exact SA.self.val
    let b : Growth (V i) := ⟨pressure H ∘ Subtype.val,fun z => pressure_two H _⟩
    have e (z : V i) : H.loc (w z) = z.val := congrFun hw z
    have bound : Soft ⊤ b.base (bar H ∘ H.loc ∘ w) := by
      apply Soft.self.mono_norm
      exact .of_forall fun z => by
        simp only [Function.comp_apply,e]
        exact (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2)).trans (Real.le_norm_self _)
    have hb : b.marks w := fun a => Growth.bound_iff_soft.mpr (Mild.val ⟨sa,bound⟩ a)
    have cost := ((determinant (hu w w.continuous (air_iff.mp sa) b hb)).soft.pow 2).eventually_pow
    filter_upwards [cost] with k hk x hx
    let z : V i := ⟨x,hx⟩
    have hz := eventually_top.mp hk z
    rw [Soft.cap_of_ge (b.two z),← eq,e] at hz
    exact hz
  obtain ⟨k,hk⟩ := (eventually_all.mpr cost).exists
  intro T b x hx
  have bar_bound : Soft ⊤ b.base (bar H ∘ x) := Soft.pi fun i => (hx (i.val)).soft
  have pressure_bound : Soft ⊤ b.base (pressure H ∘ x) := (Soft.const _).add bar_bound.norm
  apply Growth.bound_iff_soft.mpr
  refine (pressure_bound.pow k).of_le (.of_forall fun t => ?_)
  obtain ⟨i,hi⟩ := h.cover (x t)
  exact hk i _ hi

end JSP1045.PanelGrowth
#print axioms JSP1045.PanelGrowth.Upper.control
