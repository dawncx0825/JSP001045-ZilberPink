import JSP1045.PrymNodeLoop
import JSP1045.PrymNodeChartScalar
import JSP1045.PrymNodeTrivialize
import JSP1045.PrymNearOnto

/-! On the nodal chart the difference u-v equals the framed root
times a nonvanishing, invariant analytic function. -/
noncomputable section
set_option maxHeartbeats 450000
namespace JSP1045.Prym.WholeCover
open AlgebraicGeometry CategoryTheory Scheme Function
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems Analytic
open OAI.AlgebraicGeometry.ZilberPink Jacobi
open Near Filter Topology

lemma eval_root_pair {R : Type} [CommRing R] (φ : R →+* ℂ) {a b v y : R}
    (eq : a-b = 2*v*y) (g : ℂ) :
    g * φ a - g * φ b = 2 * g * φ (v*y) := by
  rw [← mul_sub,← map_sub,eq,map_mul,map_mul,map_ofNat,map_mul]
  ring

variable {K J : Hall} {X : SchFT K.A} {L : X.X.Line} {s h : X.X.Raw}
    {W : BranchSystem L s h X.π} {u : Pass J K} {C : FreeBase (hallChart J) W.ι}
    (F : WholeCover W u C) {b : (Sp (MvPolynomial C.ι J.E)).pt ℂ}
    {y : C.forget.An b} (a : SectionAt (W := W) y)

def abovePoint (z : F.disk a) : F.D.Y.pt ℂ := z.val.1.val

def RootChart {z : F.disk a} (c : BridgeChart (F.proj a) (F.exchange a) z) : Prop :=
  HolAt c.lift 0 ∧
  ∃ (v : F.Y.Raw) (k : ℂ × ℂ → ℂ),
    ((F.q.lineMap L)⁻¹).RegAt (F.D.p (F.abovePoint a z).support) v ∧ IsUnit v ∧
    AnalyticAt ℂ k 0 ∧ k 0 ≠ 0 ∧ (∀ᶠ w in 𝓝 0, k w.swap = k w) ∧
    ∀ᶠ w in 𝓝 0, w.1 - w.2 =
      k w * (F.abovePoint a (c.lift w)).eval (F.D.p.rawMap v * F.D.y)

lemma fixed_singular {z : F.disk a} (hz : z ∈ F.singular a) : F.exchange a z = z := by
  have ht := F.mem_zero (F.clock_zero a hz.1)
  let x := z.val.1
  have ny := mt (F.D.universal.toRoot.unit_iff x.1.support).mp
    (Quad.quad_sing (v := F.param _) (h := F.q.rawMap h _) (F.time_zero ht) hz.2)
  have hy := (x.1.eval_eq_zero_iff F.D.y).mpr ny
  have fixed : F.flip.hom.pt x.1 = x.1 := by
    have h := F.D.universal.pt_deck x.1
    apply F.D.universal.pt_ext _ _ h.1
    exact h.2.trans ((congrArg Neg.neg hy).trans ((neg_zero : -(0 : ℂ) = 0).trans hy.symm))
  exact Subtype.ext (Prod.ext (Subtype.ext fixed) rfl)

theorem bridge_chart [Smooth X.π] (hd : ∀ x, X.π.rdim x = 1)
    (z : F.disk a) (hz : z ∈ F.singular a) :
    ∃ c : BridgeChart (F.proj a) (F.exchange a) z, F.RootChart a c := by
  let q := toSpace (F.toAxis b) a.j
  have hq : HolIsoAt q z := F.disk_hol a z hz.1
  obtain ⟨n,v,hv,iv,root⟩ := F.local_root hd (F.mem_zero (F.clock_zero a hz.1)) hz.2
  obtain ⟨g,hg,nz,iso,zero,tm,deck⟩ := Neck.frame_scalar F.flip_over (q z) n
  let e := fun t : F.disk a => g (q t) • ((q t).val.eval n.a,(q t).val.eval n.b)
  have he : HolIsoAt e z := iso.comp hq
  have time : ∀ᶠ t in 𝓝 z, F.proj a t = (e t).1 * (e t).2 := by
    filter_upwards [F.disk_clock a z hz.1,hq.holAt.continuousAt.eventually tm] with w h h'
    exact h.symm.trans h'
  obtain ⟨c,ce,hc⟩ := Neck.bridge (F.fixed_singular a hz) he zero time (fun t => (deck (q t)).2)
  let k := fun w => 2 * g (q (c.lift w))
  have hk : HolAt (g ∘ q) (c.lift 0) := by rw [c.center];exact hg.comp hq.holAt
  refine ⟨c,hc,v,k,hv,iv,analyticAt_const.mul (hk.comp hc).analyticAt,?_,?_,?_⟩
  · unfold k
    rw [c.center]
    exact mul_ne_zero two_ne_zero nz
  · filter_upwards [c.deck] with w hw
    unfold k
    rw [hw]
    exact congrArg (2 * ·) (deck (q (c.lift w))).1
  · filter_upwards [c.left] with w hw
    rw [ce] at hw
    have eq := congrArg (fun z : ℂ × ℂ => z.1-z.2) hw.symm
    refine eq.trans ?_
    let x : F.curve.X.pt ℂ := (q (c.lift w)).val
    exact eval_root_pair (R := F.D.Y.Raw) x.eval (a := n.a) (b := n.b)
      (v := F.D.p.rawMap v) (y := F.D.y) root (g (q (c.lift w)))

end JSP1045.Prym.WholeCover
#print axioms JSP1045.Prym.WholeCover.bridge_chart
