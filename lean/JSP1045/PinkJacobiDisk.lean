import JSP1045.PinkJacobiFrame
import JSP1045.PinkPureCompactDim

noncomputable section
namespace JSP1045.Jacobi
open JSP1045.PinkGrowth
open OAI.NumberTheory.Transcendence Analytic Filter Topology Set Metric
open OAI.AlgebraicGeometry.ZilberPink AG

variable {X I : Type} [TopologicalSpace X] [Plots X] [Finite I] {d : ℕ}

structure Disk (u : X → I → ℂ) (d : ℕ) where
  F : Cn d → I → ℂ
  g : Cn d → X
  B : ℝ
  pos : 0 ≤ B
  hol : ∀ z, ‖z‖ ≤ 2 → HolAt F z
  cont : ∀ z, ‖z‖ ≤ 2 → ContinuousAt g z
  bound : ∀ z, ‖z‖ ≤ 2 → ∃ t : ℂ, ‖t‖ ≤ B ∧ F z = t • u (g z)

def Disk.covers {u : X → I → ℂ} (a : Disk u d) (x : X) :=
  ∃ (z : Cn d) (s : ℂ), ‖z‖ ≤ 1 ∧ ‖s‖ ≤ a.B ∧ u x = s • a.F z

theorem Frames.disk {u : X → I → ℂ} (h : Frames u) {x : X} (dx : HasDim x d) :
    ∃ a : Disk u d, ∀ᶠ y in 𝓝 x, a.covers y := by
  obtain ⟨r,B,b,hr,w⟩ := h x
  obtain ⟨c,hc⟩ := dx
  have t : c x ∈ c.target := c.map_source hc
  have ih : Tendsto c.symm (𝓝 (c x)) (𝓝 x) := by
    have i := (c.symm_regAt t).continuousAt.tendsto
    rwa [c.left_inv hc] at i
  obtain ⟨ε,p,m⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((c.open_target.eventually_mem t).and (ih.eventually (hr.eventually.and w)))
  let s : ℂ := ((ε/2 : ℝ) : ℂ)
  have sn : ‖s‖ = ε/2 := by simp [s,p.le]
  have sp : s ≠ 0 := norm_pos_iff.mp (sn.symm ▸ (by positivity : 0 < ε/2))
  let g (z : Cn d) := c x + s • z
  have big (z) (hz : ‖z‖ ≤ 2) : g z ∈ closedBall (c x) ε := by
    rw [mem_closedBall,dist_eq_norm]
    simp only [g,add_sub_cancel_left,norm_smul,sn]
    nlinarith
  have hg (z) : HolAt g z := holAt_of_analyticAt
    ((show AnalyticAt ℂ (fun _ : Cn d => c x) z from analyticAt_const).add
      ((show AnalyticAt ℂ (fun _ : Cn d => s) z from analyticAt_const).smul analyticAt_id))
  have gc (z) (hz : ‖z‖ ≤ 2) : HolAt (c.symm ∘ g) z :=
    (c.symm_regAt (m (big z hz)).1).comp (hg z)
  refine ⟨⟨r ∘ c.symm ∘ g,c.symm ∘ g,B,b,fun z hz =>
    (m (big z hz)).2.1.comp (f := c.symm ∘ g) (gc z hz),fun z hz => (gc z hz).continuousAt,fun z hz => ?_⟩,?_⟩
  · obtain ⟨_,t,_,ht,_,e⟩ := (m (big z hz)).2.2
    exact ⟨t,ht,e⟩
  · have cont : ContinuousAt (fun y => s⁻¹ • (c y - c x)) x :=
      by have h := c.continuousAt hc; fun_prop
    have hn : s⁻¹ • (c x - c x) ∈ ball (0 : Cn d) 1 := by simp
    filter_upwards [cont.preimage_mem_nhds (isOpen_ball.mem_nhds hn),w,c.eventually_left_inv hc]
      with y hy a k
    obtain ⟨l,_,hl,_,e,_⟩ := a
    refine ⟨_,l,(mem_ball_zero_iff.mp hy).le,hl,?_⟩
    change u y = l • r (c.symm (g (s⁻¹ • (c y - c x))))
    simpa only [g,smul_inv_smul₀ sp,add_comm (c x),sub_add_cancel,k] using e

end JSP1045.Jacobi
#print axioms JSP1045.Jacobi.Frames.disk
