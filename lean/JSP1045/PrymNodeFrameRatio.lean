import JSP1045.PrymNodePathCharts

/-! Replace a frame on the total space by one coming from the
original curve. The change of scalar is holomorphic and invariant. -/
noncomputable section
set_option maxHeartbeats 320000
namespace JSP1045.Prym.WholeCover
open AlgebraicGeometry CategoryTheory Scheme Function
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems Analytic
open OAI.AlgebraicGeometry.ZilberPink Jacobi
open Near Filter Topology
open scoped unitInterval
variable {K J : Hall} {X : SchFT K.A} {L : X.X.Line} {s h : X.X.Raw}
    {W : BranchSystem L s h X.π} {u : Pass J K} {C : FreeBase (hallChart J) W.ι}
    {F : WholeCover W u C} {q : ℂ × I → (Sp C.Y.A).pt ℂ} {x : F.curve.X.pt ℂ}
    {c : Vary.BridgeChart F.totalTime F.curve.π.pt q F.totalFlip x}

private lemma scalar_ratio {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
    (f : R →+* A) (p : A →+* B) (φ : B →+* ℂ) (v : A) (u : Rˣ) (y : B) (k : ℂ) :
    k * φ (p v * y) =
      k * φ (p (v*f u.val)) * φ (p (f (u⁻¹).val) * y) := by
  rw [mul_assoc,← map_mul,← mul_assoc,← map_mul,mul_assoc v,← map_mul,Units.mul_inv,
    map_one,mul_one]

theorem PathRoot.frame (h : F.PathRoot c) :
    ∃ (w : X.X.Raw) (k : ℂ × ℂ → ℂ),
      (L⁻¹).RegAt (F.q (F.D.p x.support)) w ∧ IsUnit w ∧
      AnalyticAt ℂ k 0 ∧ k 0 ≠ 0 ∧ (∀ᶠ z in 𝓝 0, k z.swap = k z) ∧
      ∀ᶠ z in 𝓝 0, z.1 - z.2 =
        k z * (c.lift 1 z).eval (F.D.p.rawMap (F.q.rawMap w) * F.D.y : F.D.Y.Raw) := by
  obtain ⟨hc,v,k,hv,iv,hk,nk,sk,eq⟩ := h
  obtain ⟨a,ha⟩ := L.exists_frame' (F.q (F.D.p x.support))
  let r := v * F.q.rawMap a.val
  have hr : F.Y.RegAt (F.D.p x.support) r := by
    apply LineBundle.RegAt.scheme
    simpa [r] using hv.mul (ha.pull F.q (F.D.p x.support))
  let φ := F.D.p.rawMap r
  have hp : F.D.Y.RegAt (c.lift 1 0).support φ := by rw [c.center];exact hr.map F.D.p _
  have hφ : IsUnit φ := (iv.mul (a.isUnit.map F.q.rawMap)).map F.D.p.rawMap
  let α := fun z => (c.lift 1 z).eval φ
  have hα : AnalyticAt ℂ α 0 := ((pt.regAt_eval hp).comp hc).analyticAt
  refine ⟨(a⁻¹).val,fun z => k z * α z,ha.inv,(a⁻¹).isUnit,hk.mul hα,
    mul_ne_zero nk (hφ.map (c.lift 1 0).eval).ne_zero,?_,?_⟩
  · have t : Tendsto (fun w : ℂ × ℂ => (w,(1:I))) (𝓝 0) (𝓝 (0,1)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [sk,t.eventually (c.deck 1)] with z hsw he
    change c.lift 1 z.swap = F.flip.hom.pt (c.lift 1 z) at he
    unfold α
    rw [hsw,he]
    have u : F.D.universal.deck.rawMap φ = φ := by
      change F.D.universal.deck.rawMap (F.D.p.rawMap r) = _
      rw [← RingHom.comp_apply,← Hom.comp_rawMap,F.D.universal.deck_p]
    exact congrArg (k z * ·) ((pt.eval_pt F.D.universal.deck (c.lift 1 z) φ).trans
      (congrArg (c.lift 1 z).eval u))
  filter_upwards [eq] with z he
  exact he.trans (scalar_ratio F.q.rawMap F.D.p.rawMap (c.lift 1 z).eval v a F.D.y (k z))

end JSP1045.Prym.WholeCover
#print axioms JSP1045.Prym.WholeCover.PathRoot.frame
