import JSP1045.PrymGraphDisplay
import JSP1045.PrymNearOpenSingle
import JSP1045.PrymSpanReindex
import JSP1045.PrymArcRational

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

include hc bij in
theorem Probe.paired {ε : ℝ} (J : U.Test ε) {a : AtRay Z.C o zero x}
    (ha : U.RunsAt ε a) (T : GL m ℚ) :
    PairGraph (fun v w => U.rational c M θ J ha (T.val *ᵥ D₀ *ᵥ v) w) := by
  let u := F.markedMinus (P := Z.cov) (t := a.lift 1) (ε := ε)
    U.full.axis.a c M (U.full.end_time ha) hc
  let l := LinearEquiv.ofBijective D₀.mulVecLin bij
  let t := LinearEquiv.ofBijective T.val.mulVecLin
    ⟨mulVec_injective_iff_isUnit.mpr T.isUnit,mulVec_surjective_iff_isUnit.mpr T.isUnit⟩
  exact Central.paired (Z.invol_section F U.full.axis.a) (F.exchange_proj U.full.axis.a)
    E hs (f x) U.g U.deck θ J (l.trans (t.trans u)) (fun _ _ => Iff.rfl)

include hc bij dim in
theorem Probe.pair_at (b : AtRay Z.C o zero x) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (J : U.Test ε) (a : AtRay Z.C o zero x) (ha : U.RunsAt ε a),
      ∃ T : GL m ℚ, B.tr _ _ (b.up a (.refl _)) = GeneralLinearGroup.map ρ T ∧
        PairGraph (fun v w => U.rational c M θ J ha (T.val *ᵥ D₀ *ᵥ v) w) ∧
        ∀ v w, H.observed c M θ E₀ f₀ b (D₀.map ρ *ᵥ v) w ↔
          (v,w) ∈ spanGraph (fun v w => U.rational c M θ J ha (T.val *ᵥ D₀ *ᵥ v) w) := by
  filter_upwards [U.small_iff c M θ dim zero] with ε r
  intro J a ha
  obtain ⟨g,hg⟩ := (Z.C.x.comp o).exists_pass
  obtain ⟨T,eq⟩ := Bank.Arc.basic_rational (b := Z.C.toCurveInduction) (o := o)
    (z := zero) (x := x) (g := g) B hg.symm b a
  refine ⟨T,eq,U.paired c hc M θ D₀ bij J ha T,fun v w => ?_⟩
  have h := r J a ha b (D₀.map ρ *ᵥ v) w
  rw [eq] at h
  have bT : Bijective T.val.mulVec :=
    ⟨mulVec_injective_iff_isUnit.mpr T.isUnit,mulVec_surjective_iff_isUnit.mpr T.isUnit⟩
  exact h.trans ((spanGraph.relabel (U.rational c M θ J ha) T.val bT _ _).trans
    (spanGraph.relabel (fun x y => U.rational c M θ J ha (T.val *ᵥ x) y) D₀ bij v w))

end JSP1045.Prym.MarkedSmoothing.OpenFace
#print axioms JSP1045.Prym.MarkedSmoothing.OpenFace.Probe.pair_at
