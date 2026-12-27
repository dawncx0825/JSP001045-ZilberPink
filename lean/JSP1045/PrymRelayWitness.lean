import JSP1045.PrymGraphMatched

import JSP1045.PrymRelayExactAt
import JSP1045.PrymRelayOpposite
noncomputable section
set_option maxHeartbeats 280000
namespace JSP1045.Prym.NodeOrbit.Family.Landing
open Matrix Module Filter _root_.Topology
open AlgebraicGeometry CategoryTheory Scheme SFT Function Set
open OAI.NumberTheory.Transcendence Cell Betti PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open Central OpenBundle MarkedSmoothing Near
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent FlagGeneration.CurveDetection

variable {K : Hall} {I : Type} {X : SNC K.A}
    {z : I → (base (Sp K.A) ⟶ X.U)} {N : ℕ}
    {M : Moving X z N (Sp.pt K.a.toRingHom)} {F : Family (K := K) M}
    {D : F.CompleteSplit} {E : F.Split}
    {L T : Hall} {Y : SNC L.A} {ι : Type} {y₀ : ι → (base (Sp L.A) ⟶ Y.U)}
    {n : ℕ} {Z : MarkedSmoothing Y y₀ n} {A : WholeCover Z.W Z.u Z.C}
    {o : Hom T Z.C.Y.H} {J : Hall} (u : Pass J F.a.J) (p : Pass T J)
    {D' : Z.CompactSplit} {B : A.Face Z.m.transverse.sr D' o.ψ}
    {k : Cart (Sp.map (u.comp p).ψ) B.Z F.Z.bar}
    {c : Common k D F.m.transverse.sr B.E (Z.m.transverse.sr.pull B.b.hom)}
    (R : F.Landing D E Z A o (u.comp p) B k c)
    (y : T.Mark)


variable [Current] [StiffGeometry]
    {m l r : Type} [Fintype m] [DecidableEq m] [Fintype l] [DecidableEq l] [Fintype r]
    {E₀ : Z.Split} {f₀ : C(T.Pt,(Sp Z.B.A).pt ℂ)}
    {H : ArithmeticSystem 2 Z.C.star.U.H m}
    (v : SFT.Cart (Sp.map Z.C.star.loc.ψ) Z.cov.curve A.curve)
    (hv : v.Comm v Z.cov.flip A.flip)
    (M₀ : AntiMarking Z.cov.curve Z.cov.flip H)
    (D₀ : Matrix m r ℚ) (bij : Function.Bijective D₀.mulVec)
    (dim : ∀ z, X.U.π.rdim z = 1)
    (d : ∀ z, Y.U.π.rdim z = 1) (pc : PathConnectedSpace (Y.U.pt (L.seat (L.loc L.zero))))
    {zero : o.ψ Z.C.t = 0} (b : AtRay Z.C o zero (T.loc y))
    {W : SNC J.A} {D₁ : SchFT J.A} {i : D₁ ⟶ W.U}
    {r₁ : Cart (Sp.map u.ψ) W.U F.Z.U}
    {t : Cart (Sp.map u.ψ) D₁ (nodes (X := F.Z.U) E F.regular)}
    (ht : t.Comm r₁ i (glue E F.regular))
    {Q : Panel 2 J l} {k₁ : Marking J l (Cell.pair i) 1}
    {dQ : Module.Basis l J.A ((Cell.pair i).HN 1)}
    (fr : k₁.DefinesPeriodFrame dQ Q)

local notation "ρ" => algebraMap ℚ ℚ_[2]


local notation "coord₀" => Star.openCoord u p E ht k₁ y
include hv bij dim d pc fr in
theorem certify_match [DecidableEq r] (P : Matrix r r ℚ)
    (hi : D₀.map ρ * (1 + P.map ρ) = (H.tr _ _ b.inertia).val * D₀.map ρ)
    (h : OpenFace.Matched v M₀ coord₀ D₀ b R.face E₀ f₀ P)
    {S U : Hall} {X₀ : CurveInduction S} {o' : Hom U X₀.Y.H}
    {zz : o'.ψ X₀.t = 0} {s : U.Mark}
    (V : Coeff (Lattice.Chart.H X₀) r) (a : Bank.Arc X₀ o' zz (U.loc s))
    (W₀ : Panel 2 U l) (fw : W₀.fiber s = (Q.pull p).fiber y)
    (pos : (V.tr _ _ a.inertia).val = 1 + P.map ρ) :
    ∃ (d : ℕ) (i : Matrix r (Fin d) ℚ) (j : Matrix l (Fin d) ℚ),
      Graph.Certified V a W₀ P i j (overQ (OpenFace.coords v M₀ coord₀ D₀ b R.face E₀ f₀)) :=
  Star.certify (F := F) u p E ht fr dim (s := s) V a W₀ y fw P _ pos h.1 h.2.2.1
    (R.exact_weights (Z := Z) (A := A) (H := H) (x := T.loc y) (f₀ := f₀)
      v hv M₀ (Classical.choice h.2.2.2.1) coord₀ D₀ bij dim d pc b P hi)

end JSP1045.Prym.NodeOrbit.Family.Landing
#print axioms JSP1045.Prym.NodeOrbit.Family.Landing.certify_match
