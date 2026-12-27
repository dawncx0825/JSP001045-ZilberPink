import JSP1045.PrymNodeTotal
import JSP1045.PrymNodeParamFrame
import JSP1045.PrymNodeMovingDeck
import JSP1045.PrymNodeBridge

/-! A moving axis on the actual smoothing admits ordinary and nodal
charts. Keep the root factor on the final disk for integration. -/
noncomputable section
set_option maxHeartbeats 470000
namespace JSP1045.Prym.WholeCover
open AlgebraicGeometry CategoryTheory Scheme Function
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems Analytic
open OAI.AlgebraicGeometry.ZilberPink Jacobi
open Near Filter Topology
open scoped unitInterval
variable {K J : Hall} {X : SchFT K.A} {L : X.X.Line} {s h : X.X.Raw}
    {W : BranchSystem L s h X.π} {u : Pass J K} {C : FreeBase (hallChart J) W.ι}
    (F : WholeCover W u C) {q : ℂ × I → (Sp C.Y.A).pt ℂ} {x : F.curve.X.pt ℂ}

def PathRoot (c : Vary.BridgeChart F.totalTime F.curve.π.pt q F.totalFlip x) : Prop :=
  HolAt (c.lift 1) 0 ∧
  ∃ (v : F.Y.Raw) (k : ℂ × ℂ → ℂ),
    ((F.q.lineMap L)⁻¹).RegAt (F.D.p x.support) v ∧ IsUnit v ∧
    AnalyticAt ℂ k 0 ∧ k 0 ≠ 0 ∧ (∀ᶠ w in 𝓝 0, k w.swap = k w) ∧
    ∀ᶠ w in 𝓝 0, w.1 - w.2 =
      k w * (c.lift 1 w).eval (F.D.p.rawMap v * F.D.y : F.D.Y.Raw)

theorem path_strip [Smooth X.π] (hd : ∀ x, X.π.rdim x = 1)
    (a : Vary.Motion (Near.time C) q (F.curve.π.pt x))
    (hz : F.totalTime x = 0) (ns : ¬ F.nodalPoint x) :
    ∃ c : Vary.StripChart F.totalTime F.curve.π.pt q x, HolAt (c.lift 1) 0 := by
  obtain ⟨e,h0,t,he⟩ := F.smooth_total hd x hz ns
  obtain ⟨c,_,hc⟩ := Vary.strip (p := F.totalTime) (e := e) F.curve.π.continuous_pt
    (fun _ => rfl) a (axis_time C _) he h0 (.of_forall fun z => (t z).symm)
  exact ⟨c,hc⟩

theorem path_bridge [Smooth X.π] (hd : ∀ x, X.π.rdim x = 1)
    (a : Vary.Motion (Near.time C) q (F.curve.π.pt x))
    (hz : F.totalTime x = 0) (hs : F.nodalPoint x) :
    ∃ c : Vary.BridgeChart F.totalTime F.curve.π.pt q F.totalFlip x, F.PathRoot c := by
  let := Fintype.ofFinite C.ι
  obtain ⟨n,v,hv,iv,root⟩ := F.local_root hd (F.node_time hz) hs
  obtain ⟨g,hg,ng,iso,zero,tm,deck⟩ := Neck.param_frame (x := x) n (axial C) (axis_chart C _)
  let e := fun z : F.curve.X.pt ℂ => g z • (z.eval n.a,z.eval n.b)
  have hi : HolIsoAt (fun z => (C.forget.pt (F.curve.π.pt z), e z)) x := by
    have h : (F.curve.π ≫ C.forget).pt (A := ℂ) = C.forget.pt ∘ F.curve.π.pt :=
      funext fun _ => pt.pt_comp _ _ _
    rw [h] at iso
    exact iso
  have tp : ∀ᶠ z in 𝓝 x, F.totalTime z = (e z).1 * (e z).2 := by
    filter_upwards [tm] with z ht
    exact (pt.eval_pt F.curve.π z (Sp.raw C.t)).trans ht
  have dp (z) : F.curve.π.pt (F.totalFlip z) = F.curve.π.pt z := by
    change F.curve.π.pt (F.flip.hom.pt z) = _
    rw [← pt.pt_comp,F.flip.over]
  obtain ⟨c,ce,hc⟩ := Vary.bridge (p := F.totalTime) (e := e) (d := F.totalFlip)
    F.curve.π.continuous_pt (fun _ => rfl) a (axis_time C _) hi zero tp
    (F.fixed_node hz hs) dp (fun z => (deck z).2)
  let k := fun w => 2 * g (c.lift 1 w)
  have hk : HolAt g (c.lift 1 0) := by rw [c.center];exact hg
  have t : Tendsto (fun w : ℂ × ℂ => (w,(1:I))) (𝓝 0) (𝓝 (0,1)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  refine ⟨c,hc,v,k,hv,iv,analyticAt_const.mul (hk.comp hc).analyticAt,?_,?_,?_⟩
  · unfold k
    rw [c.center]
    exact mul_ne_zero two_ne_zero ng
  · filter_upwards [t.eventually (c.deck 1)] with w hw
    change c.lift 1 w.swap = F.totalFlip (c.lift 1 w) at hw
    unfold k
    rw [hw]
    exact congrArg (2 * ·) (deck _).1
  · filter_upwards [t.eventually (c.left 1)] with w hw
    rw [ce] at hw
    have eq := congrArg (fun z : ℂ × ℂ => z.1-z.2) hw.symm
    refine eq.trans ?_
    exact eval_root_pair (R := F.D.Y.Raw) (c.lift 1 w).eval (a := n.a) (b := n.b)
      (v := F.D.p.rawMap v) (y := F.D.y) root (g (c.lift 1 w))

end JSP1045.Prym.WholeCover
#print axioms JSP1045.Prym.WholeCover.path_bridge
