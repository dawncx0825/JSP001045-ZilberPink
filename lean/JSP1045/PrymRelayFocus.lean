import JSP1045.PrymRelayEvery
import JSP1045.PrymFlexibleFocus
import JSP1045.PrymFlexibleResult
import JSP1045.PrymAntiJoin

/-! All the marks on the logarithmic section of the same realized
smoothing use the same Cartesian comparison to the outer family. -/
noncomputable section
set_option maxHeartbeats 530000
namespace JSP1045.Prym.NodeOrbit.Star
open AlgebraicGeometry CategoryTheory SFT Function Matrix
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent FlagGeneration.CurveDetection
local notation "L₂" => ℚ_[2]
local notation "ρ" => algebraMap ℚ L₂

variable [Current] {m l : Type} [Fintype m] [DecidableEq m] [Fintype l] [DecidableEq l]
variable {K T J V S : Hall} {I : Type} {X : SNC K.A}
    {z₀ : I → (base (Sp K.A) ⟶ X.U)} {N : ℕ}
    {M : Moving X z₀ N (Sp.pt K.a.toRingHom)} {F : Family (K := K) M}
    {M' : Moving (completed F.Z) (unmarked (completed F.Z)) N (Sp.pt F.a.J.a.toRingHom)}
    {G : Family (K := F.a.J) M'} {e : Pass V G.a.J} (A : Star G e) (he : e.Principal)
    (g : Pass T A.S) (p : Pass T J) (j : Pass S T)
    (Q : ArithmeticSystem 2 J l) {B : ArithmeticSystem 2 A.C.star.U.H m}
    (M₀ : AntiMarking (A.smoothing he).cov.curve (A.smoothing he).cov.flip B)
    {I' : Type} {X' : SNC S.A} {z' : I' → (base (Sp S.A) ⟶ X'.U)} {N' : ℕ}
    {D Y : MarkedSmoothing X' z' N'} {k : ℕ}
    {R : Coeff Y.C.star.U.H (Fin k)} {model : Lattice.Chart.Model Y.C.toCurveInduction R}
    {L : LogChange Y.C R model} {o : Hom L.J Y.C.Y.H}
    (trace : Y.ComparisonAt A.C ((A.narrow g).comp j.toHom)
      (A.smoothing he).cov.curve (A.smoothing he).cov.flip)
    (focus : L.Focus o)
    (H : ∀ s : T.Mark, A.sourceRay he g s → (m → L₂) → (l → L₂) → Prop)
    (anchors : ∀ (f : Pass L.J T) x, A.returned he g p f Q B x (H _ x))

def compared_marks (M₁ : AntiMarking Y.cov.curve Y.cov.flip R.toArithmeticSystem) : Prop :=
  ∃ (w : Pass Y.J S) (d : Hom Y.C.Y.H A.C.Y.H)
    (v : Pass Y.C.star.U.H A.C.star.U.H)
    (a : Cart (Sp.map v.ψ) Y.cov.curve (A.smoothing he).cov.curve),
    w.Principal ∧ w.Pointed ∧ a.Comm a Y.cov.flip (A.smoothing he).cov.flip ∧
    ∃ (time : d.ψ A.C.t = Y.C.t)
      (comm : A.C.star.loc.comp v.toHom = d.comp Y.C.star.loc)
      (base : d.comp o = (A.narrow g).comp ((j.comp w).comp L.u).toHom),
      ∀ (s : L.J.Mark) (r : MarkedRay Y.C.star.U.H
        (Bank.basicEdge Y.C.toCurveInduction o focus.2.1) (L.J.loc s).toRingHom),
      at_mark (b := Y.C.toCurveInduction) L.u A he g p (j.comp w) Q M₀ M₁
        d v a time comm base focus.1 H s r

include trace anchors in
theorem compare_all (M₁ : AntiMarking Y.cov.curve Y.cov.flip R.toArithmeticSystem) :
    A.compared_marks he g p j Q M₀ focus H M₁ := by
  have : Smooth Y.cov.curve.π := Y.cov.smooth
  have := Y.cov.proj_curve
  obtain ⟨w,d,v,a,op,pt,hk,time,comm,base⟩ :=
    MarkedSmoothing.AffineTrace.focus (g := j) (o := A.narrow g) trace focus
  refine ⟨w,d,v,a,op,pt,hk,time,comm,base,fun s r => ?_⟩
  exact at_every_mark (b := Y.C.toCurveInduction) L.u A he g p (j.comp w) Q M₀ M₁
    d v a hk time comm base focus.1 H (anchors _) s r

include trace anchors in
theorem compare_source (h : D.Source Y R) :
    ∃ M₁, A.compared_marks he g p j Q M₀ focus H M₁ := by
  obtain ⟨M₁⟩ := h.anti
  exact ⟨M₁,A.compare_all he g p j Q M₀ trace focus H anchors M₁⟩

end JSP1045.Prym.NodeOrbit.Star
#print axioms JSP1045.Prym.NodeOrbit.Star.compare_source
