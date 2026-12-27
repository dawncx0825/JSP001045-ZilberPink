import JSP1045.PrymFilChart
import JSP1045.PrymFilClass
import JSP1045.PrymFilJoin
import JSP1045.PrymNearObserved



/-! Read a whole graph class in the coordinates of the reference ray
and simultaneously restrict it to the open comparison. -/
noncomputable section
set_option maxHeartbeats 670000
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

    (D₀ : Matrix m k ℚ) (bij : Bijective D₀.mulVec)
    [Current] [StiffGeometry] (dim : ∀ x, X.U.π.rdim x = 1)


variable (b : AtRay Z.C o zero x)

local notation "target" => coords c M θ D₀ b H E₀ f₀


variable [DecidableEq k] (pc : PathConnectedSpace (X.U.pt (K.seat (K.loc K.zero))))


variable {S' : Scheme.{0}} {Y' : SFT S'} {L' : Y'.X.Line} {a' : Y'.X.Raw}
    (D' : DoubleCover L' (a'^2)) (reg : L'.Reg a') (s : S'.pt ℂ)
    [Smooth Y'.π] [DiscreteTopology ((nodes (X := Y') D' reg).pt s)]
    (h : (total D' reg).pt s ≃ₜ fiber (F.proj U.full.axis.a) 0)
    (deck : ∀ z, h ((switch D' reg).an s z) =
      onLevel (U := {(0:ℂ)}) (F.exchange U.full.axis.a) (F.exchange_proj U.full.axis.a) (h z))

include c dim pc deck in
theorem Probe.dual_read (dim' : ∀ z, Y'.π.rdim z = 1) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (J : U.Test ε) (a : AtRay Z.C o zero x) (_ha : U.RunsAt ε a),
      ∀ (φ : (k → ℚ) ≃ₗ[ℚ] Near.Corners.Comparison.minusSpace
          (F.exchange U.full.axis.a) (F.exchange_proj U.full.axis.a) ε) (P : Matrix k k ℚ),
        (∀ v, φ (P *ᵥ v) = J.logMinus (F.exchange_proj U.full.axis.a) (φ v)) →
        ∀ z : (pair (glue D' reg)).HB s ℚ 1, forgetB s ℚ 1 (glue D' reg) z = 0 → z ≠ 0 →
        ∀ v, (φ v).val = J.S (moved D' reg s h z) →
        v ≠ 0 ∧ P *ᵥ v = 0 ∧ v ∈ P.mulVecLin.range := by
  have := F.separated
  have nod := F.nodal U.full.axis.a (Z.bar_dim dim)
  have sw := F.exchange_chart U.full.axis.a (Z.bar_dim dim)
  have two := Z.two_at F U.full.axis.a dim pc U.full.center
  have read := graph_coords (m := k) D' reg s h (F.exchange_proj U.full.axis.a) deck dim' nod
    (Z.invol_section F U.full.axis.a) sw two U.hv U.A
  exact read.mono fun ε cr J a ha =>
    cr (F.star_dual (P := Z.cov) c U.full.axis.a (U.full.end_time ha) (Z.bar_dim dim)) J

end JSP1045.Prym.MarkedSmoothing.OpenFace
#print axioms JSP1045.Prym.MarkedSmoothing.OpenFace.Probe.dual_read
end




/-! Read a whole graph class in the coordinates of the reference ray
and simultaneously restrict it to the open comparison. -/
noncomputable section
set_option maxHeartbeats 670000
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

    (D₀ : Matrix m k ℚ) (bij : Bijective D₀.mulVec)
    [Current] [StiffGeometry] (dim : ∀ x, X.U.π.rdim x = 1)


variable (b : AtRay Z.C o zero x)

local notation "target" => coords c M θ D₀ b H E₀ f₀


variable [DecidableEq k] (pc : PathConnectedSpace (X.U.pt (K.seat (K.loc K.zero))))


variable {S' : Scheme.{0}} {Y' : SFT S'} {L' : Y'.X.Line} {a' : Y'.X.Raw}
    (D' : DoubleCover L' (a'^2)) (reg : L'.Reg a') (s : S'.pt ℂ)
    [Smooth Y'.π] [DiscreteTopology ((nodes (X := Y') D' reg).pt s)]
    (h : (total D' reg).pt s ≃ₜ fiber (F.proj U.full.axis.a) 0)
    (deck : ∀ z, h ((switch D' reg).an s z) =
      onLevel (U := {(0:ℂ)}) (F.exchange U.full.axis.a) (F.exchange_proj U.full.axis.a) (h z))


open Near.Corners Near.Corners.Comparison
local notation "minus" => minusSpace (F.exchange U.full.axis.a) (F.exchange_proj U.full.axis.a)

def Probe.frame (ε : ℝ) (_J : U.Test ε) (φ : (k → ℚ) ≃ₗ[ℚ] minus ε) : Prop :=
  ∃ (a : AtRay Z.C o zero x) (ha : U.RunsAt ε a) (T : GL m ℚ),
    B.tr _ _ (b.up a (.refl _)) = GeneralLinearGroup.map ρ T ∧
    ∀ v, φ v = F.markedMinus (P := Z.cov) (t := a.lift 1) (ε := ε)
      U.full.axis.a c M (U.full.end_time ha) hc (T.val *ᵥ D₀ *ᵥ v)

include hc bij dim pc deck in
theorem Probe.ready (dim' : ∀ z, Y'.π.rdim z = 1)
    (P : Matrix k k ℚ)
    (hi : D₀.map ρ * (1 + P.map ρ) = (B.tr _ _ b.inertia).val * D₀.map ρ)
    (z₁ : (pair (glue D' reg)).HB s ℚ 1)
    (nz : z₁ ≠ 0) (hz : forgetB s ℚ 1 (glue D' reg) z₁ = 0)
    (w : n → ℚ)
    (ew : puncture (F.proj U.full.axis.a) (H.deleted x U.full.axis) (moved D' reg s h z₁) =
      moved E hs (f x) U.g (θ w)) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ J : U.Test ε, ∃ φ,
      U.frame c hc M D₀ b ε J φ ∧
      (∀ v, φ (P *ᵥ v) = J.logMinus (F.exchange_proj U.full.axis.a) (φ v)) ∧
      ∀ v, (φ v).val = J.S (moved D' reg s h z₁) →
        v ≠ 0 ∧ P *ᵥ v = 0 ∧ v ∈ P.mulVecLin.range ∧ overQ (target) v w :=
  ((U.dual_read (zero := zero) (k := k) c dim pc D' reg s h deck dim').and
    ((U.probe_log c hc M θ D₀ bij dim b P hi).and
      (U.gain.and (U.full.available dim zero)))).mono fun ε u =>
    let J := Classical.choice u.2.2.1
    let a := u.2.2.2.choose
    let ha := u.2.2.2.choose_spec
    let cr := u.2.1 J a ha
    let T := cr.choose
    let t := cr.choose_spec.1
    let φ := cr.choose_spec.2.choose
    let du := cr.choose_spec.2.choose_spec
    ⟨J,φ,⟨a,ha,T,t,du.1⟩,du.2.1,fun v ev =>
      have m := u.1 J a ha φ P du.2.1 z₁ hz nz v ev
      ⟨m.1,m.2.1,m.2.2,(du.2.2 v w).mpr (by rw [ev,← ew];exact J.embed_puncture _)⟩⟩

end JSP1045.Prym.MarkedSmoothing.OpenFace
#print axioms JSP1045.Prym.MarkedSmoothing.OpenFace.Probe.ready
end
