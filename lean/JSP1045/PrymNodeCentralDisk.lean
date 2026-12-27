import JSP1045.PrymNodeRealize
import JSP1045.PrymNodeSpecialize
import JSP1045.PrymNeckTrace

/-! The disk hypotheses for the two signed central limits hold for
the actual root, the projected section, and the leading coefficient
of the ordinary differential, in a common inverse frame. -/
noncomputable section
set_option maxHeartbeats 335000
namespace JSP1045.Prym.WholeCover
open AlgebraicGeometry CategoryTheory Scheme Filter Topology
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems Analytic
open OAI.AlgebraicGeometry.ZilberPink Jacobi
open Graph Neck
local notation "D" => ℂ × ℂ
variable {K J : Hall} {X : SchFT K.A} {L : X.X.Line} {s h : X.X.Raw}
    {W : BranchSystem L s h X.π} {u : Pass J K} {C : FreeBase (hallChart J) W.ι}
    (F : WholeCover W u C) {k : Type} [Field k] {P : SNC k}
    {a : P.bar.X ⟶ X.X} {v : X.X.Raw}
    {G : D → P.bar.X.pt ℂ} {T : D → F.D.Y.pt ℂ}
    {n r : P.bar.X.Raw}
local notation "E" => reading (P := P) G
local notation "sect" => a.rawMap v * a.rawMap s

theorem central_disk (hg : HolAt G 0) (ht : HolAt T 0)
    (ea : ∀ᶠ z in 𝓝 0, a.pt (G z) = (F.D.p ≫ F.q).pt (T z))
    (tm : ∀ᶠ z in 𝓝 (0:D), z.2 = 0 → F.totalTime (T z) = 0)
    (hv : (L⁻¹).RegAt (F.q (F.D.p (T 0).support)) v)
    (hs : L.Reg s)
    (eq : ∀ᶠ x in 𝓝 (G 0).support, n x = a.rawMap v x * a.rawMap s x * r x) :
    ∀ᶠ R in 𝓝[>] (0:ℝ), CentralDisk (fun z => (T z).eval (F.scaledRoot v)) (E sect) (E n) (E r) R := by
  have hroot : AnalyticAt ℂ (fun z => (T z).eval (F.scaledRoot v)) 0 :=
    ((pt.regAt_eval (F.scaled_regular (x := T 0) hv)).comp ht).analyticAt
  have hsect : P.bar.X.RegAt (G 0).support sect := by
    apply LineBundle.RegAt.scheme
    simpa only [inv_mul_cancel] using
      (F.realize_regular (P := P.bar.X) (x := T 0) (z := G 0) ea.self_of_nhds hv).mul
        ((hs.pull a) (G 0).support)
  apply central_disks hroot (reading_analytic (P := P) hg hsect)
  have t := (pt.continuous_support.tendsto _).comp hg.continuousAt.tendsto
  filter_upwards [ea,tm,t.eventually eq] with z ez hz he z₀
  refine ⟨F.realize_square (T z) (G z) ez v (hz z₀),?_⟩
  unfold reading
  rw [← map_mul,pt.eval_def,pt.eval_def]
  exact congrArg (G z).evalOs he

lemma unframe_sign (x : F.D.Y.pt ℂ) (z : P.bar.X.pt ℂ)
    (e : a.pt z = (F.D.p ≫ F.q).pt x)
    (hv : IsUnit v) {ζ : ℂ}
    (sg : x.eval (F.scaledRoot v) * ζ = z.eval sect) :
    x.eval F.D.y * ζ = x.eval ((F.D.p ≫ F.q).rawMap s) := by
  rw [F.realize_section x z e v,← pt.pt_comp,pt.eval_pt,map_mul,map_mul,scaledRoot,map_mul,
    mul_assoc] at sg
  have h := ((hv.map (F.D.p ≫ F.q).rawMap).map x.eval).ne_zero
  simp only [Hom.comp_rawMap,RingHom.comp_apply] at sg h ⊢
  exact mul_left_cancel₀ h sg

end JSP1045.Prym.WholeCover
#print axioms JSP1045.Prym.WholeCover.central_disk
#print axioms JSP1045.Prym.WholeCover.unframe_sign
