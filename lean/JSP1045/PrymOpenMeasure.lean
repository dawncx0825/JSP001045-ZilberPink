import JSP1045.PrymNearOpenSingle
import JSP1045.PrymOpenBounds

/-! On a common radial test the observed open relation is an
epimorphism with all required monodromy and graph-space estimates. -/
noncomputable section
set_option maxHeartbeats 640000
namespace JSP1045.Prym.MarkedSmoothing.OpenFace
open AlgebraicGeometry CategoryTheory Scheme Function Set Filter Topology Matrix
open OAI.NumberTheory.Transcendence Cell PeriodBounds.MarkedSystems Betti
open OAI.AlgebraicGeometry.ZilberPink Jacobi Tangent FlagGeneration.CurveDetection
open Central Near WholeCover
local notation "L₂" => ℚ_[2]
local notation "ρ" => algebraMap ℚ L₂

variable {K D : Hall} {X : SNC K.A} {ι : Type} {z : ι → (SFT.base (Sp K.A) ⟶ X.U)}
    {N : ℕ} {Z : MarkedSmoothing X z N} {F : WholeCover Z.W Z.u Z.C}
    {o : Hom D Z.C.Y.H}
    {S : Scheme.{0}} {Y : SFT S} {L : Y.X.Line} {sa : Y.X.Raw}
    {E : DoubleCover L (sa^2)} {hs : L.Reg sa} {f : C(D.Pt,S.pt ℂ)}
    {H : Z.OpenFace F o (Y := Y) E hs f}
    {E₀ : Z.Split} {f₀ : C(D.Pt,(Sp Z.B.A).pt ℂ)}
    (c : SFT.Cart (Sp.map Z.C.star.loc.ψ) Z.cov.curve F.curve)
    (hc : c.Comm c Z.cov.flip F.flip)
    {x : D.Pt} {zero : o.ψ Z.C.t = 0}
    {m n k r : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r] [Fintype k]
    {B : ArithmeticSystem 2 Z.C.star.U.H m} (M : AntiMarking Z.cov.curve Z.cov.flip B)
    (U : H.Probe E₀ f₀ x)
    (θ : (n → ℚ) ≃ₗ[ℚ] (pair (glue (X := Y) E hs)).HB (f x) ℚ 1)
    (η : (r → ℚ) ≃ₗ[ℚ] Z.relAt E₀ (f₀ x))
    (γ : Matrix r k ℚ)
    (col : ∀ w, w ∈ γ.mulVecLin.range ↔ forgetB _ ℚ 1 (glue E₀ Z.reg) (η w) = 0)
    [Current] [StiffGeometry] (dim : ∀ x, X.U.π.rdim x = 1)
    (pc : PathConnectedSpace (X.U.pt (K.seat (K.loc K.zero))))
    (base : ∀ x, Z.pointBase (Z.C.Y.H.seat (o.pt x)) = f₀ x)

include hc col dim pc base in
theorem Probe.measured (empty : Z.deleted F U.full.axis.a = ∅)
    (one : ∀ {ε : ℝ} (J : U.Test ε), ∃ (z : Z.relAt E₀ (f₀ x))
      (w : (pair (glue (X := Y) E hs)).HB (f x) ℚ 1),
      forgetB _ ℚ 1 (glue E₀ Z.reg) z = 0 ∧ forgetB _ ℚ 1 (glue E hs) w = 0 ∧
      w ≠ 0 ∧ J.Rel (J.S (moved E₀ Z.reg (f₀ x) (U.full.g.trans (Corners.unpunctured _ empty)) z))
        (moved E hs (f x) U.g w))
    (j : AtRay Z.C o zero x → Matrix m r L₂)
    (comp : ∀ a v w, MarkedSmoothing.observed c M η a v w ↔ j a *ᵥ w = v) :
    ∃ (a : AtRay Z.C o zero x), ∃ A β,
      OpenData (H.observed c M θ E₀ f₀ a) ((B.tr _ _ a.inertia)⁻¹.val - 1) (j a * γ.map ρ)
        (fun w => forgetB _ ℚ 1 (glue E hs) (θ w) = 0) A β := by
  have := F.separated
  have nod := F.nodal U.full.axis.a (Z.bar_dim dim)
  have sw := F.exchange_chart U.full.axis.a (Z.bar_dim dim)
  have two := Z.two_at F U.full.axis.a dim pc U.full.center
  have bound := open_bounds (m := m) E₀ Z.reg (f₀ x) U.full.g empty
    (Z.invol_section F U.full.axis.a) (F.exchange_proj U.full.axis.a) U.full.deck
    E hs (f x) U.g U.deck θ η γ col
    (fun z => (Scheme.Hom.rdim_baseChange Z.a.U.pb z).trans (dim _)) nod sw two U.hv U.A U.full.A U.full.V
  have both := U.simultaneous c M θ dim η base zero
  obtain ⟨ε,h,sp,sim,⟨J⟩,⟨R⟩,a,ha⟩ := (bound.and ((U.full.spin_path (zero := zero)).and
    (both.and (U.gain.and (U.full.gain.and (U.full.available dim zero)))))).exists
  obtain ⟨sh,r₀,r⟩ := sim R J a ha
  obtain ⟨q,eq,hr⟩ := sp a ha
  let u := F.markedMinus (P := Z.cov) (t := a.lift 1) (ε := ε) U.full.axis.a c M (U.full.end_time ha) hc
  have l := F.log_marked (P := Z.cov) (t := a.lift 1) (ε := ε)
    U.full.axis.a c hc M (U.full.end_time ha) J q hr
  have inert : (B.tr _ _ a.inertia).val = (B.betti (a.lift 1) (a.lift 1) (.mk q)).val.map ρ := by
    rw [eq,← ArithmeticSystem.map_betti]
    rfl
  exact ⟨a,h J R sh u _ _ l inert (U.full.rational c M η R ha) (U.rational c M θ J ha)
    _ (j a) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) r
    (fun v w => (r₀ v w).symm.trans (comp a v w)) (one J)⟩

end JSP1045.Prym.MarkedSmoothing.OpenFace
#print axioms JSP1045.Prym.MarkedSmoothing.OpenFace.Probe.measured
