import JSP1045.FrameCost
import JSP1045.UpperModerate

/-! Sound panels satisfy the local motion criterion and hence are moderate
as soon as their entries have a semialgebraic majorant on each lift. -/
noncomputable section
namespace JSP1045.PanelGrowth

open Set _root_.Topology Filter Matrix FrameInput
open OAI.NumberTheory.Transcendence Geo
open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Coefficients Jacobi.GrowthData

variable {H : Hall} {n : Type} [Fintype n] [DecidableEq n] {X : Panel 2 H n}

set_option maxHeartbeats 550000 in
theorem frame_motion (hv : X.Sound) :
    ∃ (J : Type) (_ : Fintype J) (f : H.Pt → J → ℝ) (K : H.Pt → ℝ),
      Motion H (frameSize X.P) f K := by
  obtain ⟨b,hb⟩ := frame_linear hv
  let S := inputs b
  let K (y : H.Pt) := 1 + ∑ _i : n, ∑ j, cost b y j
  refine ⟨S × Bool,inferInstance,coord S,K,?_,fun s => zero_le_one.trans (one_frame _ s),
    sa S,cont S,?_,?_,?_⟩
  · have c := hv.cont
    unfold frameSize
    fun_prop
  · have sc (a : H.A) : SA univ (fun y : H.Pt => y a) := air_iff.mp SA.self a
    unfold K
    sadef
  · intro y
    exact add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun j _ => (cost_pos _ j y).le)
  intro y s h
  choose U hu hr using hb s
  have m : ∀ᶠ a in 𝓝 s, ∀ i j, a ∈ U i j :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => hu i j
  refine ⟨_,m,fun u hu v hv => ?_⟩
  change _ ≤ K y * frameSize X.P s * gap S (H.loc v) (H.loc u)
  have fs := one_frame X.P s
  have gn := gap_nonneg S (H.loc v) (H.loc u)
  unfold K
  rw [add_mul,add_mul]
  apply le_trans _ (le_add_of_nonneg_left (by have : 0 ≤ frameSize X.P s := zero_le_one.trans fs; positivity))
  rw [frameSize,frameSize,add_sub_add_left_eq_sub,← Finset.sum_sub_distrib,
    Finset.sum_mul,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← Finset.sum_sub_distrib, Finset.sum_mul,Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ =>
    entry_cost b s y h i j u v (hr i j _ (hu i j) _ (hv i j)))

theorem SemiBound.upper (hv : X.Sound) (hs : SemiBound H (frameSize X.P)) : Upper X.P := by
  obtain ⟨J,_,f,K,h⟩ := frame_motion hv
  intro S _ _ _ x cx sx b hb i j
  apply Growth.bound_iff_soft.mpr
  refine (h.bound hs cx sx hb).soft.mono_norm (.of_forall fun t => ?_)
  exact (entry_frame X.P (x t) i j).trans (Real.le_norm_self _)

theorem SemiBound.moderate (hv : X.Sound) (hi : X.BettiIntegral)
    (hs : SemiBound H (frameSize X.P)) : Moderate X.P :=
  Upper.moderate hv hi (hs.upper hv)

end JSP1045.PanelGrowth
#print axioms JSP1045.PanelGrowth.SemiBound.moderate
