import JSP1045.SliceSource
import JSP1045.MarkFrobGeometric
import JSP1045.MarkFrobChart

import JSP1045.MarkIntegral

/-! Reduce the semiabelian branch to geometric fiber tests, period
bounds and an auxiliary curve degeneration. -/
noncomputable section
namespace JSP1045.HallTile
open AlgebraicGeometry CategoryTheory Set Matrix Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Groups
open PeriodBounds.GeometricFamilies PeriodBounds.MarkedSystems
open Cell Geo MumfordTate SFT PanelGauge
open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.AG
open OAI.AlgebraicGeometry.ZilberPink.Period
open OAI.AlgebraicGeometry.ZilberPink.Jacobi.PeriodGeneration
open BettiFrame.Family

variable {H : Hall} {P : SNC H.A} {y : Option (Fin 1) → (SFT.base (Sp H.A) ⟶ P.U)}

open BettiFrame FlagGeneration CurveDetection

attribute [local instance] Tangent.Edge.current

set_option maxHeartbeats 560000 in
theorem from_geometric [CurveCriterion] {L : Hall}
    {Q : SNC L.A} {z : Option (Fin 1) → (SFT.base (Sp L.A) ⟶ Q.U)} {n : ℕ}
    {m : Marking L (Fin n) (Q.U.markCell z) 1}
    {dR : Basis (Fin n) L.A ((Q.U.markCell z).HN 1)} {V : Panel 2 L (Fin n)}
    (hi : Complex.I ∈ L.E) (frame : m.DefinesPeriodFrame dR V)
    (fr : FrobWeight.GeometricTest Q)
    {K : Hall} (u : Pass K L) (C : GL (Fin n) ℚ) (D : GL (Fin n) K.A)
    {J : Hall} (f : Pass J K) {i : FI}
    (b : Box (n := FI.of (Fin n)) i ((panel (V.dual.pull u) C D).pull f))
    (good : b.X.Good)
    (ex : ∃ (B : Hall) (e : Pass B J), DenseFinite e ∧ SliceAt (Q.U.markCell z) (u.comp (f.comp e))) :
    Measured b.X.V := by
  let := inputMixed
  let := inputLog
  let := MarkArtin.laws
  let := MarkArtin.maps
  let := @MetricVelocity.of_prerequisites MarkArtin.kit
  have w := (fr.openTest.absolute (Option (Fin 1))).chart (u := u) (C := C) (D := D)
    (f := f) (i := i) (V := V) frame b
  refine Exists.elim ex fun B e => Exists.elim e fun g' hg => ?_
  exact measured_of_slice (L := L) (H := K) (J := J) (K := B) (n := Fin n) (i := i)
    (X := Q.U.markCell z) (m := m) (d := dR) (V := V)
    (compatible Q z) frame hi u C D f b good w g' hg.1 hg.2

end JSP1045.HallTile
#print axioms JSP1045.HallTile.from_geometric
