import JSP1045.PrymOpenLanding
import JSP1045.PrymBasicNarrow

/-! Specialization to the inner family on the originally specified
section. The same total smoothing supports both central comparisons. -/
noncomputable section
set_option maxHeartbeats 1400000
namespace JSP1045.Prym.NodeOrbit.Star
open AlgebraicGeometry CategoryTheory Scheme SFT Function Set
open OAI.NumberTheory.Transcendence Cell Betti PeriodBounds.MarkedSystems
open Central Near

variable {K T V : Hall} {I : Type} {X : SNC K.A}
    {z : I → (base (Sp K.A) ⟶ X.U)} {N : ℕ}
    {M : Moving X z N (Sp.pt K.a.toRingHom)} {F : Family (K := K) M}
    {M' : Moving (completed F.Z) (unmarked (completed F.Z)) N (Sp.pt F.a.J.a.toRingHom)}
    {G : Family (K := F.a.J) M'} {e : Pass V G.a.J} (A : Star G e) (he : e.Principal)
    (g : Pass T A.S) (q : Pass T F.a.J)
    (eq : (e.comp A.p).comp g = G.a.zero.comp q)
    (hm : M'.m = forgetMarks F.m) (hl : G.b.bar.hom.lineMap M'.m.L = G.m.L)
    (D : F.CompleteSplit) (E : F.Split)
    {Z : MarkedSmoothing (K := A.genericGround) G.Z (unmarked G.Z) N}

abbrev sourceRay (s : T.Mark) :=
  AtRay (A.smoothing he).C (A.narrow g) (A.narrow_zero he g) (T.loc s)

def pushRay {s : T.Mark} (a : A.sourceRay he g s) : A.atMark (g.lift s) :=
  Bank.basicPush (b := A.C.toCurveInduction) (o := A.o) (o' := A.narrow g)
    A.zero g rfl a (g.loc_lift s).symm

end JSP1045.Prym.NodeOrbit.Star
#print axioms JSP1045.Prym.NodeOrbit.Star.pushRay
