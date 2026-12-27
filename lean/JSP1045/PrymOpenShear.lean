import JSP1045.PrymTowerReturn
import JSP1045.PrymOpenAlgebra

/-! Transfer shear invariance along a path in the smaller family. -/
noncomputable section
set_option maxHeartbeats 440000
namespace JSP1045.Prym.NodeOrbit.Star
open AlgebraicGeometry CategoryTheory Function SFT Matrix Filter _root_.Topology
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies Cell
open OAI.AlgebraicGeometry.ZilberPink Coefficients FlagGeneration.CurveDetection
local notation "L" => ℚ_[2]
local notation "ρ" => algebraMap ℚ L
local notation "Loops" => Path.Homotopic.Quotient

variable {K V : Hall} {I : Type} {X : SNC K.A}
    {z : I → (base (Sp K.A) ⟶ X.U)} {N : ℕ}
    {M : Moving X z N (Sp.pt K.a.toRingHom)} {F : Family (K := K) M}
    {e : Pass V F.a.J} (A : Star F e) [Tangent.Current]
    {m n l : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [Fintype l] [DecidableEq l] (B : ArithmeticSystem 2 A.C.star.U.H m)
    {T : Hall} (g : Pass T A.S) {s : T.Mark} (b : A.atMark (g.lift s))

theorem shear_along {t : T.Mark} (a : A.atMark (g.lift t))
    (nil : A.residue B b * A.residue B b = 0)
    {G H : (m → L) → (n → L) → Prop}
    (path : ∀ v w, H ((Ray.along B g b a (Ray.track s t)).val *ᵥ v) w ↔ G v w)
    (shear : ∀ v w, G v w → ∀ z : L, G (v + z • (A.residue B b *ᵥ v)) w)
    (v w) (h : H v w) (z : L) : H (v + z • (A.residue B a *ᵥ v)) w := by
  have eq : (B.tr _ _ b.inertia)⁻¹.val = 1 + A.residue B b := by
    unfold residue
    abel
  obtain ⟨c,hc⟩ := Ray.residue_trans B b a eq nil
  let R := Ray.move B (g.lift s) (g.lift t) b a (Ray.track (g.lift s) (g.lift t))
  change A.residue B a = c • (R.val * A.residue B b * R⁻¹.val) at hc
  have read (u y) : H (R.val *ᵥ u) y ↔ G u y := by
    have e := path u y
    rw [Ray.along,Ray.track_send] at e
    exact e
  have inv : R.val *ᵥ R⁻¹.val *ᵥ v = v := by rw [mulVec_mulVec,Units.mul_inv,one_mulVec]
  have ok := (read _ _).mp (show H (R.val *ᵥ R⁻¹.val *ᵥ v) w by rw [inv];exact h)
  have u := (read _ _).mpr (shear _ _ ok (z*c))
  rw [mulVec_add,inv,mulVec_smul] at u
  rw [hc,smul_mulVec,← mulVec_mulVec,← mulVec_mulVec,smul_smul]
  exact u

end JSP1045.Prym.NodeOrbit.Star
#print axioms JSP1045.Prym.NodeOrbit.Star.shear_along
