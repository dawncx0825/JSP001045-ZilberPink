import JSP1045.PrymGraphOverQ
import JSP1045.PrymGraphTurn
import JSP1045.PrymGraphVariation

/-! Inertia and the domain of the rational quotient graph in an
arbitrary inner marking. -/
noncomputable section
set_option maxHeartbeats 640000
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

private theorem log_zero_matrix {m k T : Type} [Fintype m] [DecidableEq m] [Fintype k]
    [AddCommGroup T] [Module ℚ T] (u : (m → ℚ) ≃ₗ[ℚ] T)
    (R : Matrix m m ℚ) (L : T →ₗ[ℚ] T)
    (log : ∀ v, u ((R - 1) *ᵥ v) = L (u v))
    (A : Matrix m m ℚ) (C : Matrix m k ℚ) (P : Matrix k k ℚ)
    (p : A * C * P = (R - 1) * (A * C)) (v : k → ℚ) (h : P *ᵥ v = 0) :
    L (u (A *ᵥ C *ᵥ v)) = 0 := by
  rw [← log,show A *ᵥ C *ᵥ v = (A * C) *ᵥ v from mulVec_mulVec ..,
    mulVec_mulVec,← p,← mulVec_mulVec,h,mulVec_zero,map_zero]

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

include U hc bij dim pc in
theorem Probe.fixed_at (P : Matrix k k ℚ)
    (hi : D₀.map ρ * (1 + P.map ρ) = (B.tr _ _ b.inertia).val * D₀.map ρ) :
    P * P = 0 ∧ ∀ v, P *ᵥ v = 0 → ∃ w, overQ (target) v w := by
  have := F.separated
  have nod := F.nodal U.full.axis.a (Z.bar_dim dim)
  have sw := F.exchange_chart U.full.axis.a (Z.bar_dim dim)
  have two := Z.two_at F U.full.axis.a dim pc U.full.center
  obtain ⟨ε,ex,sp,hnext,⟨J⟩,a,ha⟩ := ((nod.range_eq_ker sw two U.hv).and
    ((U.full.spin_path (zero := zero)).and ((U.compare c hc M θ D₀ bij dim b).and
      (U.gain.and (U.full.available dim zero))))).exists
  obtain ⟨q,eq,hr⟩ := sp a ha
  obtain ⟨T,t,read⟩ := hnext J a ha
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
  have inj : Function.Injective (T.val * D₀).mulVec := by
    intro x y e
    rw [← mulVec_mulVec,← mulVec_mulVec] at e
    exact bij.injective (mulVec_injective_iff_isUnit.mpr T.isUnit e)
  refine ⟨compare_sq inj p sq,fun v h => ?_⟩
  have zeroL := log_zero_matrix u R _ log T.val D₀ P p v h
  obtain ⟨w,hw⟩ := Central.kernel_read (Z.invol_section F U.full.axis.a)
    (F.exchange_proj U.full.axis.a) E hs (f x) U.g U.deck θ J (ex J.S J.spec J.T J.tr)
    _ zeroL
  exact ⟨w,(read v w).mpr hw⟩

end JSP1045.Prym.MarkedSmoothing.OpenFace
#print axioms JSP1045.Prym.MarkedSmoothing.OpenFace.Probe.fixed_at
