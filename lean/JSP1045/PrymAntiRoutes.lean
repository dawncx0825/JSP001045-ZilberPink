import JSP1045.PrymFlexibleRoutes
import JSP1045.PrymAntiRelay

/-! The same rational anti-invariant coordinates intertwine both
the inertia operator and every pointed arithmetic transport. -/
noncomputable section
set_option maxHeartbeats 260000
namespace JSP1045.Prym.Bank
open AlgebraicGeometry CategoryTheory SFT
open Matrix OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent
open Lattice.Chart FlagGeneration.CurveDetection
local notation "ρ" => algebraMap ℚ ℚ_[2]

variable [Current] {S T D J F : Hall} {b : CurveInduction S} {c : CurveInduction T}
    {o : Hom D b.Y.H} {j : Hom J c.Y.H}
    (z : o.ψ b.t = 0) (e : j.ψ c.t = 0) (w : Pass J D)
    (d : Hom c.Y.H b.Y.H) (v : Pass (H c) (H b))
    (time : d.ψ b.t = c.t) (comm : b.star.loc.comp v.toHom = d.comp c.star.loc)
    (base : d.comp j = o.comp w.toHom)
    {u : Pass J T} (r : c.x.comp j = u.toHom)
    (a : MarkedRay (H c) (basicEdge c j e) (J.loc J.zero).toRingHom)

variable {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {R : ArithmeticSystem 2 (H c) n} {P : ArithmeticSystem 2 (H b) m}
    {X : SchFT (H c).A} {σ : X ⟶ X} {Y : SchFT (H b).A} {τ : Y ⟶ Y}
    [Smooth X.π] [IsProjective X.π]
    (M : AntiMarking X σ R) (N : AntiMarking Y τ P)
    (k : Cart (Sp.map v.ψ) X Y) (commutes : k.Comm k σ τ)
local notation "dest" => directRay (b := b) (c := c) z e w d v time comm base a
local notation "start" => basicArc (b := c) (g := u) r a

include commutes in
theorem anti_routes :
    ∃ C : Matrix m n ℚ, Function.Bijective C.mulVec ∧
      (∀ x, N.pulledCoord v k (a.lift 1) (C *ᵥ x) = (M.coord (a.lift 1) x).val) ∧
      C.map ρ * (R.tr _ _ (start).inertia).val =
        (P.tr _ _ (dest).inertia).val * C.map ρ ∧
      ∀ (F : Hall) (f : Pass F J) (p : f.lift F.zero = J.zero) (q : F.Anchor),
        C.map ρ * (R.tr _ _ ((start).up start (Prym.Ray.based f p q))).val =
          (P.tr _ _ ((dest).up dest (Prym.Ray.based (w.comp f) (congrArg w.lift p) q))).val *
            C.map ρ := by
  obtain ⟨C,h,co,tr⟩ := M.match_cart N v k commutes ((start).lift 1)
  have t := arc_to_outer (b := b) (c := c) z e w d v time comm base r a
  refine ⟨C,h,co,?_,fun F f p q => ?_⟩
  · rw [← t.1]
    exact tr _
  rw [← t.2 F f p q]
  exact tr _

end JSP1045.Prym.Bank
#print axioms JSP1045.Prym.Bank.anti_routes
