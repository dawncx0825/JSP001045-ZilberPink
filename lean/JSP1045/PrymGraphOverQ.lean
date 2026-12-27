import JSP1045.PrymGraphProbe
import JSP1045.PrymGraphRational

/-! A radial observation in new rational coordinates is the graph of
a quotient of a rational subspace. The actual radius, marking and
change of path are retained for period comparisons. -/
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

    (D₀ : Matrix m k ℚ) (bij : Bijective D₀.mulVec)
    [Current] [StiffGeometry] (dim : ∀ x, X.U.π.rdim x = 1)


variable (b : AtRay Z.C o zero x)

def coords (H : Z.OpenFace F o (Y := Y) E hs f) (E₀ : Z.Split)
    (f₀ : C(D.Pt,(Sp Z.B.A).pt ℂ)) (v : k → L₂) (w : n → L₂) : Prop :=
  H.observed c M θ E₀ f₀ b (D₀.map ρ *ᵥ v) w

local notation "target" => coords c M θ D₀ b H E₀ f₀

include hc bij dim in
theorem Probe.compare :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (J : U.Test ε) (a : AtRay Z.C o zero x) (ha : U.RunsAt ε a),
      ∃ T : GL m ℚ, B.tr _ _ (b.up a (.refl _)) = GeneralLinearGroup.map ρ T ∧
        ∀ v w, overQ (target) v w ↔ U.rational c M θ J ha (T.val *ᵥ D₀ *ᵥ v) w := by
  filter_upwards [U.pair_at c hc M θ D₀ bij dim b] with ε r
  intro J a ha
  obtain ⟨T,t,h,eq⟩ := r J a ha
  have e := h.descend (G := target) eq
  exact ⟨T,t,fun v w => by rw [e]⟩

include hc bij dim in
theorem graph_overQ (H : Z.OpenFace F o (Y := Y) E hs f) (E₀ : Z.Split)
    (base : ∀ x, Z.pointBase (Z.C.Y.H.seat (o.pt x)) = f₀ x) :
    PairGraph (overQ (coords c M θ D₀ b H E₀ f₀)) ∧
    ∀ v w, coords c M θ D₀ b H E₀ f₀ v w ↔
      (v,w) ∈ spanGraph (overQ (coords c M θ D₀ b H E₀ f₀)) := by
  obtain ⟨A⟩ := scope_exists (Z := Z) dim base F E₀ zero x
  obtain ⟨V,_⟩ := H.trim dim A
  obtain ⟨ε,r,⟨J⟩,a,ha⟩ := ((V.pair_at c hc M θ D₀ bij dim b).and
    (V.gain.and (V.full.available dim zero))).exists
  obtain ⟨T,t,h,eq⟩ := r J a ha
  rw [h.descend (G := coords c M θ D₀ b H E₀ f₀) eq]
  exact ⟨h,eq⟩

end JSP1045.Prym.MarkedSmoothing.OpenFace
#print axioms JSP1045.Prym.MarkedSmoothing.OpenFace.Probe.compare
#print axioms JSP1045.Prym.MarkedSmoothing.OpenFace.graph_overQ
