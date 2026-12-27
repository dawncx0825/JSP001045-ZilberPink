import JSP1045.PrymFixedCoords
import JSP1045.PrymStrongSeed
import JSP1045.PrymRelayRows
import JSP1045.PrymOpenStar
import JSP1045.PrymStarSmoothing
import JSP1045.PrymRelayTests
noncomputable section
set_option maxHeartbeats 590000
namespace JSP1045.Prym.NodeOrbit
open AlgebraicGeometry CategoryTheory Function Module SFT
open OAI.NumberTheory.Transcendence Groups Cell PeriodBounds.GeometricFamilies PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Coefficients Jacobi Tangent FlagGeneration.CurveDetection
open OAI.NumberTheory.Transcendence Betti
open Filter _root_.Topology
open HallTile BettiFrame BettiFrame.Family Central

def AnalysisPlan [Current] [StiffGeometry] (N : ℕ) : Prop :=
  ∀ {H K J T S V : Hall} {I : Type} [Finite I] [Nontrivial I] {X : SNC K.A}
    {z : I → (base (Sp K.A) ⟶ X.U)}
    {M : Moving X z N (Sp.pt K.a.toRingHom)} (F : Family (K := K) M)
    {M' : Moving (completed F.Z) (unmarked (completed F.Z)) N (Sp.pt F.a.J.a.toRingHom)}
    {G : Family (K := F.a.J) M'} {e : Pass V G.a.J}
    (A : Star G e) (he : e.Principal) (g : Pass T A.S) (u : Pass J F.a.J)
    (p : Pass T J) (j₀ : Pass S T) (a : Pass S H)
    {d : ℕ} (W : Panel 2 H (Fin d))
    (E : F.Split) {Y : SNC J.A} {D : SchFT J.A} {i : D ⟶ Y.U}
    {r : Cart (Sp.map u.ψ) Y.U F.Z.U}
    {t : Cart (Sp.map u.ψ) D (nodes (X := F.Z.U) E F.regular)}
    (ht : t.Comm r i (glue E F.regular))
    {l : ℕ} (Q : Panel 2 J (Fin l))
    (k : Marking J (Fin l) (Cell.pair i) 1)
    (b : Basis (Fin l) J.A ((Cell.pair i).HN 1))
    (π : (Q.pull (p.comp j₀)).Map (W.pull a))

    {D₀ : F.CompleteSplit}
    {P : WholeCover (A.smoothing he).W (A.smoothing he).u (A.smoothing he).C}
    {D' : (A.smoothing he).CompactSplit}
    {Y₀ : P.Face (A.smoothing he).m.transverse.sr D' (A.narrow g).ψ}
    {j : Cart (Sp.map (u.comp p).ψ) Y₀.Z F.Z.bar}
    {o : Common j D₀ F.m.transverse.sr Y₀.E ((A.smoothing he).m.transverse.sr.pull Y₀.b.hom)}
    (R : F.Landing D₀ E (A.smoothing he) P (A.narrow g) (u.comp p) Y₀ j o)
    (E₀ : (A.smoothing he).Split)
    (c : SFT.Cart (Sp.map A.C.star.loc.ψ) (A.smoothing he).cov.curve P.curve)
    (hc : c.Comm c (A.smoothing he).cov.flip P.flip)
    (root : c.hom.rawMap P.D.y = (A.smoothing he).cov.D.y)
    (projection : c.hom ≫ P.D.p ≫ P.q = (A.smoothing he).cov.D.p ≫ (A.smoothing he).cov.q)
    (aligned : j.hom = Y₀.b.hom ≫ (G.liftBar e).hom ≫ G.b.bar.hom)
    (line : j.hom.lineMap F.m.L = Y₀.b.hom.lineMap (A.smoothing he).m.L)
    (sectionEq : j.hom.rawMap F.m.s = Y₀.b.hom.rawMap (A.smoothing he).m.s)
    {m : ℕ} {B : ArithmeticSystem 2 A.C.star.U.H (Fin m)}
    (M₀ : AntiMarking (A.smoothing he).cov.curve (A.smoothing he).cov.flip B)
    {I' : Type} {X' : SNC S.A} {z' : I' → (base (Sp S.A) ⟶ X'.U)}
    (Z₁ Y₁ : MarkedSmoothing X' z' N) {k₁ : ℕ}
    (V₁ : Coeff Y₁.C.star.U.H (Fin k₁)),
    W.Sound → W.Integral → W.BettiIntegral → Moderate W.P → IsAffineHom X.U.π →
    (∀ x, X.U.π.rdim x = 1) → PathConnectedSpace (X.U.pt (K.seat (K.loc K.zero))) →
    M'.m = forgetMarks F.m → G.b.bar.hom.lineMap M'.m.L = G.m.L →
    (e.comp A.p).comp g = G.a.zero.comp (u.comp p) →
    u.Pointed → p.Pointed → p.Principal → j₀.Pointed →
    (∀ i, (u.comp (p.comp j₀)).ψ (F.a.coord i) = 0) →
    Function.Injective K.a.toRingHom → Function.Injective z → DenseFinite a → a.Pointed →
    Function.Injective S.a.toRingHom → π.Epi → Nontrivial (D.pt (J.seat J.a)) →
    k.Lattice → k.DefinesPeriodFrame b Q → Q.Sound → Q.Integral → Q.BettiIntegral →
    (∀ x, X'.U.π.rdim x = 1) → PathConnectedSpace (X'.U.pt (S.seat (S.loc S.zero))) →
    Y₁.StrongAt A.C ((A.narrow g).comp j₀.toHom)
      (A.smoothing he).cov.curve (A.smoothing he).cov.flip →
    Y₁.C.Centered → Y₁.C.FixedCoords → V₁.Good → V₁.w = 1 →
    MinusAction Y₁.C.star.U.H Y₁.cov.curve Y₁.cov.flip V₁.toArithmeticSystem →
    Z₁.Source Y₁ V₁ → (Y₁.coupled V₁).Good → (Y₁.coupled V₁).w = 0 →
    (∀ {U : Hall} (f : Pass U T) v, A.returned he g p f Q.toArithmeticSystem B v
       (A.open_observation he g u p R E₀ c M₀ ht (k := k) _ v)) →
    (∀ {U : Hall} (f : Pass U T) (v : A.sourceRay he g (f.lift U.zero)),
      ∀ᶠ q in 𝓝 (1 : U.Anchor), ∃ t : ℚ_[2],
        (B.tr _ _ (v.up v (f.sendLift U.zero U.zero q))).val *
          ((B.tr _ _ v.inertia)⁻¹.val - 1) =
          t • ((B.tr _ _ v.inertia)⁻¹.val - 1)) →

    ∀ (w : Pass Y₁.J S) (d : Hom Y₁.C.Y.H A.C.Y.H) (v : Pass Y₁.C.star.U.H A.C.star.U.H)
      (a : Cart (Sp.map v.ψ) Y₁.cov.curve (A.smoothing he).cov.curve),
      w.Principal → w.Pointed → a.Comm a Y₁.cov.flip (A.smoothing he).cov.flip →
      ∀ (time : d.ψ A.C.t = Y₁.C.t)
        (comm : A.C.star.loc.comp v.toHom = d.comp Y₁.C.star.loc),
      A.C.x.comp d = (A.C.x.comp ((A.narrow g).comp j₀.toHom)).comp (w.toHom.comp Y₁.C.x) →
      (∀ {L : Hall} (i : Hom L Y₁.C.Y.H), i.ψ Y₁.C.t = 0 →
        d.comp i = (((A.narrow g).comp j₀.toHom).comp w.toHom).comp (Y₁.C.x.comp i)) →
      ∃ (M₁ : AntiMarking Y₁.cov.curve Y₁.cov.flip V₁.toArithmeticSystem)
        (model : Lattice.Chart.Model Y₁.C.toCurveInduction V₁)
        (L : LogChange Y₁.C V₁ model) (o' : Hom L.J Y₁.C.Y.H)
        (focus : L.Focus o')
        (base : d.comp o' = (A.narrow g).comp ((j₀.comp w).comp L.u).toHom)
        (n₀ : Type) (_ : Fintype n₀) (D₀ : Matrix (Fin k₁) n₀ L.J.A)
        (D₁ : Matrix (Fin l) n₀ L.J.A),
        A.AnalyticTests he g u p R E₀ c M₀ ht (k := k) focus (j₀.comp w) M₁ d v a time comm base D₀ D₁ Q

end JSP1045.Prym.NodeOrbit
#print axioms JSP1045.Prym.NodeOrbit.AnalysisPlan
