import JSP1045.PrymFilCupStar
import JSP1045.PrymGraphOverQ
import JSP1045.PrymGraphTurn
import JSP1045.PrymGraphVariation

/-! Keep the actual radial transport and its linear equivalence
when measuring the reference graph and the logarithm. -/
noncomputable section
set_option maxHeartbeats 1020000
namespace JSP1045.Prym.MarkedSmoothing.OpenFace
open AlgebraicGeometry CategoryTheory Scheme Function Set Filter Topology Matrix
open OAI.NumberTheory.Transcendence Cell PeriodBounds.MarkedSystems Betti
open OAI.AlgebraicGeometry.ZilberPink Jacobi Tangent FlagGeneration.CurveDetection
open Central Near WholeCover
local notation "L₂" => ℚ_[2]
local notation "ρ" => algebraMap ℚ L₂

private theorem log_sq_matrix {m T : Type} [Fintype m] [DecidableEq m]
    [AddCommGroup T] [Module ℚ T] (u : (m → ℚ) ≃ₗ[ℚ] T)
    (R : Matrix m m ℚ) (L : T →ₗ[ℚ] T)
    (log : ∀ v, u ((R - 1) *ᵥ v) = L (u v)) (sq : ∀ x, L (L x) = 0) :
    (R - 1) * (R - 1) = 0 := by
  apply mulVec_injective
  funext v
  rw [← mulVec_mulVec,zero_mulVec,← u.injective.eq_iff,log,log,sq,map_zero]

private theorem log_transport {m k T : Type} [Fintype m] [DecidableEq m] [Fintype k]
    [AddCommGroup T] [Module ℚ T] (u : (m → ℚ) ≃ₗ[ℚ] T)
    (R : Matrix m m ℚ) (L : T →ₗ[ℚ] T)
    (log : ∀ v, u ((R - 1) *ᵥ v) = L (u v))
    (A : Matrix m m ℚ) (C : Matrix m k ℚ) (P : Matrix k k ℚ)
    (p : A * C * P = (R - 1) * (A * C)) :
    u (A *ᵥ C *ᵥ 0) = 0 ∧ ∀ v, u (A *ᵥ C *ᵥ P *ᵥ v) = L (u (A *ᵥ C *ᵥ v)) := by
  constructor
  · rw [mulVec_zero,mulVec_zero,map_zero]
  intro v
  rw [← log,mulVec_mulVec _ A C,mulVec_mulVec,p,mulVec_mulVec _ A C,mulVec_mulVec]

private theorem compose_test {m k n T : Type} [Fintype m] [DecidableEq m] [Fintype k]
    [AddCommGroup T] [Module ℚ T] (u : (m → ℚ) ≃ₗ[ℚ] T)
    (A : GL m ℚ) (D : Matrix m k ℚ) (bij : Bijective D.mulVec) (P : Matrix k k ℚ)
    (L : T →ₗ[ℚ] T) (Y : (k → ℚ) → (n → ℚ) → Prop) (R : T → (n → ℚ) → Prop)
    (lg : ∀ v, u (A.val *ᵥ D *ᵥ P *ᵥ v) = L (u (A.val *ᵥ D *ᵥ v)))
    (rd : ∀ v w, Y v w ↔ R (u (A.val *ᵥ D *ᵥ v)) w) :
    ∃ φ : (k → ℚ) ≃ₗ[ℚ] T, (∀ v, φ v = u (A.val *ᵥ D *ᵥ v)) ∧
      (∀ v, φ (P *ᵥ v) = L (φ v)) ∧ (∀ v w, Y v w ↔ R (φ v) w) := by
  let l := LinearEquiv.ofBijective D.mulVecLin bij
  let y := LinearEquiv.ofBijective A.val.mulVecLin
    ⟨mulVec_injective_iff_isUnit.mpr A.isUnit,mulVec_surjective_iff_isUnit.mpr A.isUnit⟩
  exact ⟨l.trans (y.trans u),fun _ => rfl,lg,rd⟩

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

include hc in
private theorem Probe.rational_iff {ε : ℝ} (J : U.Test ε) (a : AtRay Z.C o zero x)
    (ha : U.RunsAt ε a) (v : m → ℚ) (w : n → ℚ) :
    U.rational c M θ J ha v w ↔ J.Rel
      (F.markedMinus (P := Z.cov) (t := a.lift 1) (ε := ε)
        U.full.axis.a c M (U.full.end_time ha) hc v).val (moved E hs (f x) U.g (θ w)) := Iff.rfl

include U hc bij dim in
private theorem Probe.probe_step (P : Matrix k k ℚ)
    (hi : D₀.map ρ * (1 + P.map ρ) = (B.tr _ _ b.inertia).val * D₀.map ρ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (J : U.Test ε) (a : AtRay Z.C o zero x) (ha : U.RunsAt ε a),
      ∀ T : GL m ℚ, B.tr _ _ (b.up a (.refl _)) = GeneralLinearGroup.map ρ T →
      let u := F.markedMinus (P := Z.cov) (t := a.lift 1) (ε := ε)
        U.full.axis.a c M (U.full.end_time ha) hc
      ∀ v, u (T.val *ᵥ D₀ *ᵥ P *ᵥ v) =
        J.logMinus (F.exchange_proj U.full.axis.a) (u (T.val *ᵥ D₀ *ᵥ v)) := by
  have := F.separated
  filter_upwards [U.full.spin_path (zero := zero)] with ε sp
  intro J a ha T t
  obtain ⟨q,eq,hr⟩ := sp a ha
  let u := F.markedMinus (P := Z.cov) (t := a.lift 1) (ε := ε)
    U.full.axis.a c M (U.full.end_time ha) hc
  let R := (B.betti (a.lift 1) (a.lift 1) (.mk q)).val
  have log : ∀ v, u ((R - 1) *ᵥ v) = J.logMinus (F.exchange_proj U.full.axis.a) (u v) :=
    F.log_marked (P := Z.cov) (t := a.lift 1) (ε := ε)
      U.full.axis.a c hc M (U.full.end_time ha) J q hr
  have inert : (B.tr _ _ a.inertia).val = R.map ρ := by
    rw [eq,← ArithmeticSystem.map_betti]
    rfl
  have sq := log_sq_matrix u R _ log (J.log_sq (F.exchange_proj U.full.axis.a))
  have sq' : ((B.tr _ _ a.inertia).val - 1) * ((B.tr _ _ a.inertia).val - 1) = 0 := by
    rw [inert,← map_diff,← Matrix.map_mul,sq,Matrix.map_zero _ (_root_.map_zero _)]
  have tr := Prym.Ray.radial (D := D) (x := x) B b a sq'
  rw [t,inert] at tr
  change T.val.map ρ * (B.tr _ _ b.inertia).val = R.map ρ * T.val.map ρ at tr
  have co : (T.val * D₀).map ρ * (1 + P.map ρ) = R.map ρ * (T.val * D₀).map ρ := by
    rw [Matrix.map_mul,Matrix.mul_assoc,hi,← Matrix.mul_assoc,tr,Matrix.mul_assoc]
  have p := compare_diff co
  exact (log_transport u R _ log T.val D₀ P p).2

include U hc bij dim in
theorem Probe.probe_log (P : Matrix k k ℚ)
    (hi : D₀.map ρ * (1 + P.map ρ) = (B.tr _ _ b.inertia).val * D₀.map ρ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (J : U.Test ε) (a : AtRay Z.C o zero x) (ha : U.RunsAt ε a),
      ∃ T : GL m ℚ, B.tr _ _ (b.up a (.refl _)) = GeneralLinearGroup.map ρ T ∧
        ∃ φ : (k → ℚ) ≃ₗ[ℚ] Near.Corners.Comparison.minusSpace
          (F.exchange U.full.axis.a) (F.exchange_proj U.full.axis.a) ε,
        (∀ v, φ v = F.markedMinus (P := Z.cov) (t := a.lift 1) (ε := ε)
          U.full.axis.a c M (U.full.end_time ha) hc (T.val *ᵥ D₀ *ᵥ v)) ∧
        (∀ v, φ (P *ᵥ v) = J.logMinus (F.exchange_proj U.full.axis.a) (φ v)) ∧
        ∀ v w, overQ (target) v w ↔ J.Rel (φ v).val (moved E hs (f x) U.g (θ w)) :=
  ((U.probe_step c hc M D₀ bij dim b P hi).and (U.compare c hc M θ D₀ bij dim b)).mono
    fun ε both J a ha =>
      let cr := both.2 J a ha
      let T := cr.choose
      let t := cr.choose_spec.1
      let u := F.markedMinus (P := Z.cov) (t := a.lift 1) (ε := ε)
        U.full.axis.a c M (U.full.end_time ha) hc
      ⟨T,t,compose_test u T D₀ bij P (J.logMinus (F.exchange_proj U.full.axis.a)) (overQ (target))
        (fun v w => J.Rel v.val (moved E hs (f x) U.g (θ w))) (both.1 J a ha T t)
        fun v w => (cr.choose_spec.2 v w).trans (U.rational_iff c hc M θ J a ha _ _)⟩

end JSP1045.Prym.MarkedSmoothing.OpenFace
#print axioms JSP1045.Prym.MarkedSmoothing.OpenFace.Probe.probe_log
