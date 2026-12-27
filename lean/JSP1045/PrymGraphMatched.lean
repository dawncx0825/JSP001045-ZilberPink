import JSP1045.PrymGraphOutput

/-! A single statement records the arithmetic coordinates, quotient
columns and all sufficiently small geometric tests of those columns. -/
noncomputable section
set_option maxHeartbeats 250000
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



def Matched (H : Z.OpenFace F o (Y := Y) E hs f) (E₀ : Z.Split)
    (f₀ : C(D.Pt,(Sp Z.B.A).pt ℂ)) (P : Matrix k k ℚ) : Prop :=
  let G := coords c M θ D₀ b H E₀ f₀
  P * P = 0 ∧ (∀ v w, G v w ↔ (v,w) ∈ spanGraph (overQ G)) ∧
  (∃ (d : ℕ) (i : Matrix k (Fin d) ℚ) (j : Matrix n (Fin d) ℚ),
    Function.Injective i.mulVec ∧ Surjective j.mulVec ∧ P.mulVecLin.ker ≤ i.mulVecLin.range ∧
    ∀ v w, overQ G v w ↔ ∃ x, i *ᵥ x = v ∧ j *ᵥ x = w) ∧
  Nonempty (H.Probe E₀ f₀ x) ∧
  ∀ U : H.Probe E₀ f₀ x,
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (J : U.Test ε) (a : AtRay Z.C o zero x) (ha : U.RunsAt ε a),
      ∃ T : GL m ℚ, B.tr _ _ (b.up a (.refl _)) = GeneralLinearGroup.map ρ T ∧
        ∀ v w, overQ G v w ↔ U.rational c M θ J ha (T.val *ᵥ D₀ *ᵥ v) w

include hc bij dim pc in
theorem matched (H : Z.OpenFace F o (Y := Y) E hs f) (E₀ : Z.Split)
    (base : ∀ x, Z.pointBase (Z.C.Y.H.seat (o.pt x)) = f₀ x)
    (P : Matrix k k ℚ) (hi : D₀.map ρ * (1 + P.map ρ) = (B.tr _ _ b.inertia).val * D₀.map ρ) :
    Matched c M θ D₀ b H E₀ f₀ P := by
  obtain ⟨A⟩ := scope_exists (Z := Z) dim base F E₀ zero x
  obtain ⟨V,_⟩ := H.trim dim A
  obtain ⟨sq,read,col⟩ := quotient_columns c hc M θ D₀ bij dim b pc H E₀ base P hi
  exact ⟨sq,read,col,⟨V⟩,fun U => U.compare c hc M θ D₀ bij dim b⟩

end JSP1045.Prym.MarkedSmoothing.OpenFace
#print axioms JSP1045.Prym.MarkedSmoothing.OpenFace.matched
