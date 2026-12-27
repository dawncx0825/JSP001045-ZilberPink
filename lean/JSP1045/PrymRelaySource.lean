import JSP1045.PrymRelayRows
import JSP1045.PrymRelayFocus

/-! Compare every logarithmic section of the chosen source panel
with the relative cohomology of the original open curve. -/
noncomputable section
set_option maxHeartbeats 510000
namespace JSP1045.Prym.NodeOrbit
open AlgebraicGeometry CategoryTheory SFT Function Set Matrix
open OAI.NumberTheory.Transcendence Cell Betti PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent FlagGeneration.CurveDetection
open Central Near MarkedSmoothing
local notation "L₂" => ℚ_[2]
local notation "ρ" => algebraMap ℚ L₂

variable {K T V J : Hall} {I : Type} {X : SNC K.A}
    {z : I → (base (Sp K.A) ⟶ X.U)} {N : ℕ}
    {M : Moving X z N (Sp.pt K.a.toRingHom)} {F : Family (K := K) M}
    {M' : Moving (completed F.Z) (unmarked (completed F.Z)) N (Sp.pt F.a.J.a.toRingHom)}
    {G : Family (K := F.a.J) M'} {e : Pass V G.a.J} (A : Star G e) (he : e.Principal)
    (g : Pass T A.S) (u : Pass J F.a.J) (p : Pass T J)
    (dim : ∀ x, X.U.π.rdim x = 1)
    (pc : PathConnectedSpace (X.U.pt (K.seat (K.loc K.zero))))

namespace Star
variable [Current] [StiffGeometry]

variable {E : F.Split} {D : F.CompleteSplit}
    {P : WholeCover (A.smoothing he).W (A.smoothing he).u (A.smoothing he).C}
    {D' : (A.smoothing he).CompactSplit}
    {Y : P.Face (A.smoothing he).m.transverse.sr D' (A.narrow g).ψ}
    {j : Cart (Sp.map (u.comp p).ψ) Y.Z F.Z.bar}
    {o : Common j D F.m.transverse.sr Y.E ((A.smoothing he).m.transverse.sr.pull Y.b.hom)}
    (R : F.Landing D E (A.smoothing he) P (A.narrow g) (u.comp p) Y j o)
    (E₀ : (A.smoothing he).Split)
    (c : SFT.Cart (Sp.map A.C.star.loc.ψ) (A.smoothing he).cov.curve P.curve)
    (hc : c.Comm c (A.smoothing he).cov.flip P.flip)
    {m n l : Type} [Fintype m] [DecidableEq m] [Fintype l] [DecidableEq l]
    [Fintype n] [DecidableEq n] 
    {B : ArithmeticSystem 2 A.C.star.U.H m}
    (M₀ : AntiMarking (A.smoothing he).cov.curve (A.smoothing he).cov.flip B)
    (s : T.Mark)
    (Q₀ : G.Split)
    {W₀ : SNC V.A} {D₀ : SchFT V.A} {u₀ : D₀ ⟶ W₀.U}
    {r₀ : Cart (Sp.map e.ψ) W₀.U G.Z.U}
    {t₀ : Cart (Sp.map e.ψ) D₀ (nodes (X := G.Z.U) Q₀ G.regular)}
    (ht₀ : t₀.Comm r₀ u₀ (glue Q₀ G.regular))
    {P₀ : ArithmeticSystem 2 V n} {l₀ : Marking V n (Cell.pair u₀) 1}
    (fr₀ : l₀.DefinesArithmeticTransport P₀)

    {W : SNC J.A} {D₁ : SchFT J.A} {i : D₁ ⟶ W.U}
    {r : Cart (Sp.map u.ψ) W.U F.Z.U}
    {t : Cart (Sp.map u.ψ) D₁ (nodes (X := F.Z.U) E F.regular)}
    (ht : t.Comm r i (glue E F.regular))
    {Q : ArithmeticSystem 2 J l} {k : Marking J l (Cell.pair i) 1}
    (fr : k.DefinesArithmeticTransport Q)
    (sc₀ : Scalars L₂ (sailAction P₀ (A.p.lift A.s)))
    (sc : Scalars L₂ (sailAction Q (p.lift s)))
    (pu : u.Pointed) (hp : p.Principal)
    (inj : Function.Injective (T.eval s)) (nt : Nontrivial (D₁.pt (J.seat J.a)))

    {S : Hall} (j₀ : Pass S T) {I' : Type} {X' : SNC S.A}
    {z' : I' → (base (Sp S.A) ⟶ X'.U)} {N' : ℕ}
    {Z₁ Y₁ : MarkedSmoothing X' z' N'} {k₁ : ℕ}
    {V₁ : Coeff Y₁.C.star.U.H (Fin k₁)}
    {model : Lattice.Chart.Model Y₁.C.toCurveInduction V₁}
    {L : LogChange Y₁.C V₁ model} {o' : Hom L.J Y₁.C.Y.H}
    (trace : Y₁.ComparisonAt A.C ((A.narrow g).comp j₀.toHom)
      (A.smoothing he).cov.curve (A.smoothing he).cov.flip)
    (focus : L.Focus o')

local notation "measured" => A.open_observation he g u p R E₀ c M₀ ht (k := k)

include dim pc hc ht₀ fr₀ ht fr sc₀ sc pu hp inj nt trace in
theorem open_source (src : Z₁.Source Y₁ V₁) :
    ∃ M₁, A.compared_marks he g p j₀ Q M₀ focus measured M₁ :=
  A.compare_source he g p j₀ Q M₀ trace focus measured
    (A.anchors he g u p dim pc R E₀ c hc M₀ s Q₀ ht₀ fr₀ ht fr sc₀ sc pu hp inj nt) src

include dim pc hc ht₀ fr₀ ht fr sc₀ sc pu hp inj nt trace in
theorem open_compare (M₁ : AntiMarking Y₁.cov.curve Y₁.cov.flip V₁.toArithmeticSystem) :
    A.compared_marks he g p j₀ Q M₀ focus measured M₁ :=
  A.compare_all he g p j₀ Q M₀ trace focus measured
    (A.anchors he g u p dim pc R E₀ c hc M₀ s Q₀ ht₀ fr₀ ht fr sc₀ sc pu hp inj nt) M₁

end Star
end JSP1045.Prym.NodeOrbit
#print axioms JSP1045.Prym.NodeOrbit.Star.open_source
#print axioms JSP1045.Prym.NodeOrbit.Star.open_compare
