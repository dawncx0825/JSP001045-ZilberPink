import JSP1045.PrymNearOpenPass
import JSP1045.PrymBasicNarrow
import JSP1045.PrymRayGraph
/-! Transport of the open relation on the larger edge along a change of face. -/
noncomputable section
set_option maxHeartbeats 260000
namespace JSP1045.Prym.MarkedSmoothing.OpenFace
open AlgebraicGeometry CategoryTheory Scheme Function Set Filter Topology
open OAI.NumberTheory.Transcendence Cell PeriodBounds.MarkedSystems Betti
open OAI.AlgebraicGeometry.ZilberPink Jacobi Tangent FlagGeneration.CurveDetection
open Central Near WholeCover Matrix Bank
open scoped unitInterval

variable {K D : Hall} {X : SNC K.A} {ι : Type} {z : ι → (SFT.base (Sp K.A) ⟶ X.U)}
    {N : ℕ} {Z : MarkedSmoothing X z N} {F : WholeCover Z.W Z.u Z.C}
    {o : Hom D Z.C.Y.H}
    {S : Scheme.{0}} {Y : SFT S} {L : Y.X.Line} {sa : Y.X.Raw}
    {E : DoubleCover L (sa^2)} {hs : L.Reg sa} {f : C(D.Pt,S.pt ℂ)}
    (H : Z.OpenFace F o (Y := Y) E hs f)
    {E₀ : Z.Split} {f₀ : C(D.Pt,(Sp Z.B.A).pt ℂ)}
    {P : InteriorCover Z.W Z.u Z.C}
    (c : SFT.Cart (Sp.map Z.C.star.loc.ψ) P.curve F.curve)

local notation "L₂" => ℚ_[2]
local notation "ρ" => algebraMap ℚ L₂
local notation "Paths" => Path.Homotopic.Quotient

variable {H}
    {x y : D.Pt} {zero : o.ψ Z.C.t = 0}
    {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {B : ArithmeticSystem 2 Z.C.star.U.H m}
    (M : AntiMarking P.curve P.flip B)
    {J : Hall} (g : Pass D J) {o₀ : Hom J Z.C.Y.H}
    (eo : o = o₀.comp g.toHom) (zero₀ : o₀.ψ Z.C.t = 0)
    {s t : D.Mark} (a : AtRay Z.C o zero (D.loc s)) (b : AtRay Z.C o zero (D.loc t))

variable [Current] [StiffGeometry] (H E₀)
    (dim : ∀ x, X.U.π.rdim x = 1)
    (base : ∀ x, Z.pointBase (Z.C.Y.H.seat (o.pt x)) = f₀ x)
    (η : ∀ i : D.Mark, (n → ℚ) ≃ₗ[ℚ] (pair (glue (X := Y) E hs)).HB (f (D.loc i)) ℚ 1)

include dim base in
theorem explicit_paths (zr : o.ψ Z.C.t = 0)
    (Q : ArithmeticSystem 2 D n)
    (flat : ∀ {i j : D.Mark} (p : Paths (D.loc i) (D.loc j)) w,
      H.stable.rel.tr ℚ 1 p (η i w) = η j ((Q.betti i j p).val *ᵥ w)) :
    (∀ (i : D.Mark) (a : AtRay Z.C o zr (D.loc i)) (q : Paths (D.loc i) (D.loc i)) v w,
      H.observed c M (η i) E₀ f₀ a v w →
      H.observed c M (η i) E₀ f₀ a ((Ray.action B g i (pushRay g eo zero₀ a) (D.sail q)).val *ᵥ v)
        ((Q.tr i i (D.sail q)).val *ᵥ w)) ∧
    (∀ (i j : D.Mark) (a : AtRay Z.C o zr (D.loc i)) (b : AtRay Z.C o zr (D.loc j)) v w,
      H.observed c M (η j) E₀ f₀ b ((Ray.along B g (s := i) (t := j)
        (pushRay g eo zero₀ a) (pushRay g eo zero₀ b) (Ray.track i j)).val *ᵥ v) w ↔
      H.observed c M (η i) E₀ f₀ a v w) := by
  constructor
  · intro i b q v w hv
    exact H.observed_pass E₀ c M g eo zero₀ b b dim base (η i) (η i) Q q
      (flat (i := i) (j := i) q) v w hv
  intro i j x y v w
  refine H.observed_track E₀ c M g eo zero₀ x y dim base (η i) (η j) ?_ v w
  intro z
  rw [flat (i := i) (j := j),Q.betti_loc,Units.val_one,one_mulVec]

end JSP1045.Prym.MarkedSmoothing.OpenFace
#print axioms JSP1045.Prym.MarkedSmoothing.OpenFace.explicit_paths
