import JSP1045.PrymNearOpenObserved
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

abbrev pushRay : AtRay Z.C o₀ zero₀ (J.loc (g.lift s)) :=
  basicPush (b := Z.C.toCurveInduction) zero₀ g eo a (g.loc_lift s).symm

variable [Current] [StiffGeometry] (H E₀)
    (dim : ∀ x, X.U.π.rdim x = 1)
    (base : ∀ x, Z.pointBase (Z.C.Y.H.seat (o.pt x)) = f₀ x)
    (η : (n → ℚ) → (pair (glue (X := Y) E hs)).HB (f (D.loc s)) ℚ 1)
    (θ : (n → ℚ) → (pair (glue (X := Y) E hs)).HB (f (D.loc t)) ℚ 1)

omit [StiffGeometry] in
lemma push_up (p : D.Route (D.loc s) (D.loc t)) :
    (pushRay g eo zero₀ a).up (pushRay g eo zero₀ b) (g.sendLift s t p) = a.up b p :=
  basicPush_up (b := Z.C.toCurveInduction) (z' := zero) zero₀ g eo a b
    (g.loc_lift s).symm (g.loc_lift t).symm p

include dim base in
theorem observed_track
    (flat : ∀ w, H.stable.rel.tr ℚ 1
      ((Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath s t)).map D.loc)
        (η w) = θ w)
    (v : m → L₂) (w : n → L₂) :
    H.observed c M θ E₀ f₀ b ((Ray.along B g (s := s) (t := t)
      (pushRay g eo zero₀ a) (pushRay g eo zero₀ b) (Ray.track s t)).val *ᵥ v) w ↔
    H.observed c M η E₀ f₀ a v w := by
  unfold Ray.along Ray.move
  rw [push_up]
  exact H.observed_iff_transfer E₀ c M η θ dim base zero _ flat a b v w

include dim base in
theorem observed_pass (Q : ArithmeticSystem 2 D n)
    (p : Path.Homotopic.Quotient (D.loc s) (D.loc t))
    (flat : ∀ w, H.stable.rel.tr ℚ 1 p (η w) = θ ((Q.betti s t p).val *ᵥ w))
    (v : m → L₂) (w : n → L₂) (h : H.observed c M η E₀ f₀ a v w) :
    H.observed c M θ E₀ f₀ b
      ((B.tr _ _ ((pushRay g eo zero₀ a).up (pushRay g eo zero₀ b)
        (g.sendLift s t (D.sail p)))).val *ᵥ v) ((Q.tr s t (D.sail p)).val *ᵥ w) := by
  rw [push_up,← ArithmeticSystem.map_betti]
  exact H.observed_transport E₀ c M dim base zero _ _ p η θ (Q.betti s t p).val
    flat a b v w h

end JSP1045.Prym.MarkedSmoothing.OpenFace
#print axioms JSP1045.Prym.MarkedSmoothing.OpenFace.observed_pass
#print axioms JSP1045.Prym.MarkedSmoothing.OpenFace.observed_track
