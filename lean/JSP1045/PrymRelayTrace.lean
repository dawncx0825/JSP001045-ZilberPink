import JSP1045.PrymFlexibleRelay
import JSP1045.PrymAntiRoutes

/-! Push the comparison at the outer face to a single prescribed
normal ray on the inner family. Retain both anti-invariant markings
and the rational comparison matrix of the Cartesian square. -/
noncomputable section
set_option maxHeartbeats 390000
namespace JSP1045.Prym
open AlgebraicGeometry CategoryTheory SFT Function Matrix
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent FlagGeneration.CurveDetection
local notation "L₂" => ℚ_[2]
local notation "ρ" => algebraMap ℚ L₂

variable [Current] {m n l : Type} [Fintype m] [DecidableEq m] [Fintype l] [DecidableEq l]
    [Fintype n] [DecidableEq n] {S U : Hall} {b : CurveInduction S}
    {o : Hom U b.Y.H} {z : o.ψ b.t = 0} (u : Pass U S)

namespace NodeOrbit.Star
variable {K T J V : Hall} {I : Type} {X : SNC K.A}
    {z₀ : I → (base (Sp K.A) ⟶ X.U)} {N : ℕ}
    {M : Moving X z₀ N (Sp.pt K.a.toRingHom)} {F : Family (K := K) M}
    {M' : Moving (completed F.Z) (unmarked (completed F.Z)) N (Sp.pt F.a.J.a.toRingHom)}
    {G : Family (K := F.a.J) M'} {e : Pass V G.a.J} (A : Star G e) (he : e.Principal)
    (g : Pass T A.S) (p : Pass T J) (j : Pass S T)
    (Q : ArithmeticSystem 2 J l) {B : ArithmeticSystem 2 A.C.star.U.H m}
    {R : ArithmeticSystem 2 (b.star.U.H) n}
    {Y : SchFT (b.star.U.H).A} {σ : Y ⟶ Y}
    [Smooth Y.π] [IsProjective Y.π]
    (M₀ : AntiMarking (A.smoothing he).cov.curve (A.smoothing he).cov.flip B)
    (M₁ : AntiMarking Y σ R)
    (d : Hom b.Y.H A.C.Y.H) (v : Pass (b.star.U.H) A.C.star.U.H)
    (k : Cart (Sp.map v.ψ) Y (A.smoothing he).cov.curve)
    (hk : k.Comm k σ (A.smoothing he).cov.flip)
    (time : d.ψ A.C.t = b.t) (comm : A.C.star.loc.comp v.toHom = d.comp b.star.loc)
    (base : d.comp o = (A.narrow g).comp (j.comp u).toHom)
    (r : b.x.comp o = u.toHom)
    (a : MarkedRay (b.star.U.H) (Bank.basicEdge b o z) (U.loc U.zero).toRingHom)

local notation "dest" => Bank.directRay (b := A.C.toCurveInduction) (c := b)
  (A.narrow_zero he g) z (j.comp u) d v time comm base a
local notation "start" => Bank.basicArc (b := b) (g := u) r a

include hk in
theorem trace_relay (H : (m → L₂) → (l → L₂) → Prop)
    (h : A.returned he g p (j.comp u) Q B (dest) H) :
    ∃ C : Matrix m n ℚ, Bijective C.mulVec ∧
      (∀ x, M₀.pulledCoord v k (a.lift 1) (C *ᵥ x) = (M₁.coord (a.lift 1) x).val) ∧
      C.map ρ * (R.tr _ _ (start).inertia).val = (B.tr _ _ (dest).inertia).val * C.map ρ ∧
      Bank.Relayed u start R ((Q.pull (p.comp j)).pull u) (fun x w => H (C.map ρ *ᵥ x) w) := by
  obtain ⟨C,bij,co,hi,ht⟩ := Bank.anti_routes (b := A.C.toCurveInduction) (c := b)
    (A.narrow_zero he g) z (j.comp u) d v time comm base r a M₁ M₀ k hk
  refine ⟨C,bij,co,hi,?_⟩
  rw [Q.pull_comp p j,← (Q.pull p).pull_comp j u]
  exact relay u start R A he g p j Q B dest C hi ht H h

end NodeOrbit.Star
end JSP1045.Prym
#print axioms JSP1045.Prym.NodeOrbit.Star.trace_relay
