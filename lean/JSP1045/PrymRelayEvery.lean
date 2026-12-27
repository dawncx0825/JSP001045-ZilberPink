import JSP1045.PrymRelayTrace
import JSP1045.PrymRelayMarks

/-! At every mark use the same inner and outer geometric systems.
At the anchor also retain the full finite arithmetic comparison. -/
noncomputable section
set_option maxHeartbeats 520000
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

    (H : ∀ s : T.Mark, A.sourceRay he g s → (m → L₂) → (l → L₂) → Prop)
    (anchors : ∀ x, A.returned he g p (j.comp u) Q B x (H _ x))
    (s : U.Mark)
    (a : MarkedRay b.star.U.H (Bank.basicEdge b o z) (U.loc s).toRingHom)
local notation "dest" => Bank.directRay (b := A.C.toCurveInduction) (c := b)
  (A.narrow_zero he g) z (j.comp u) d v time comm base a

def at_mark : Prop :=
  ∃ (C : Matrix m n ℚ) (P : Matrix n n ℚ), Bijective C.mulVec ∧
    (∀ x, M₀.pulledCoord v k (a.lift 1) (C *ᵥ x) = (M₁.coord (a.lift 1) x).val) ∧
    (R.tr _ _ a.inertia).val = 1 + P.map ρ ∧
    C.map ρ * (1 + P.map ρ) = (B.tr _ _ (dest).inertia).val * C.map ρ ∧
    ∀ e : s = U.zero, Bank.Relayed u
      (Bank.basicArc (b := b) (g := u) (x := U.loc U.zero) r (e ▸ a))
      R ((Q.pull (p.comp j)).pull u) (fun x w => H _ dest (C.map ρ *ᵥ x) w)

include hk anchors in
theorem at_every_mark :
    at_mark u A he g p j Q M₀ M₁ d v k time comm base r H s a := by
  by_cases eq : s = U.zero
  · subst s
    obtain ⟨C,bij,co,hi,act⟩ := trace_relay u A he g p j Q M₀ M₁ d v k hk
      time comm base r a (H _ _) (anchors _)
    obtain ⟨P,t⟩ := (Bank.basicArc (b := b) (g := u) r a).positive_matrix R
    rw [t] at hi
    rw [Bank.basic_inertia] at t
    exact ⟨C,P,bij,co,t,hi,fun _ => act⟩
  obtain ⟨C,P,bij,co,t,hi⟩ := Bank.anti_at (b := A.C.toCurveInduction) (c := b)
    (A.narrow_zero he g) z (j.comp u) d v time comm base r s a M₁ M₀ k hk
  exact ⟨C,P,bij,co,t,hi,fun e => False.elim (eq e)⟩

end NodeOrbit.Star
end JSP1045.Prym
#print axioms JSP1045.Prym.NodeOrbit.Star.at_every_mark
