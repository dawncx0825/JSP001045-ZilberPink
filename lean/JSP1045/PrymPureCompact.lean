import JSP1045.PrymCompact
import JSP1045.PrymNodeFrame


/-! The projective smooth interior of the Prym family. The punctured
chart already provides the differential coordinates. -/
noncomputable section
namespace JSP1045.Prym
open OAI.NumberTheory.Transcendence
open AlgebraicGeometry CategoryTheory Module Cell
open OAI.NumberTheory.Transcendence Geo PeriodBounds.GeometricFamilies PeriodBounds.MarkedSystems
open PeriodDerivatives

open JSP1045.BettiFrame JSP1045.BettiFrame.Family

section
variable {H : Hall} (A : SchFT H.A) [Smooth A.π] [IsProjective A.π]
    {n : Type} [Fintype n] [DecidableEq n]
    {m : Marking H n (single A) 1} {d : Basis n H.A ((single A).HN 1)}
    {V : Panel 2 H n}

theorem compact_fits [Geo.Comparison] [BettiMarkingLaws] [Betti.AnRegular]
    {ι : Type} [Fintype ι] {t : ι → H.A} (etch : Etched t)
    (frame : m.DefinesPeriodFrame d V) : ∃ ω, V.Fits ω := by
  let F : Discrete Unit ⥤ SchFT H.A := (Functor.const _).obj A
  let W := Cell.single (Discrete.mk ())
  let e : single A ≅ W.map F := (mapSingleIso F _).symm
  have c : Compatible (single A) := Compatible.single (SnPair.compact A)
  obtain ⟨Z,⟨g⟩⟩ := c
  have c' : Compatible (W.map F) := ⟨Z, ⟨g ≪≫ e⟩⟩
  have c0 : Compatible (single A) := ⟨Z,⟨g⟩⟩
  have sm (j) : Smooth (F.obj j).π := inferInstanceAs (Smooth A.π)
  have : Module.Finite H.A ((single A).HN 1) := Module.Finite.of_basis d
  have fin := Module.Finite.of_surjective (pullN 1 e.inv) (pullN_onto e.symm 1)
  obtain ⟨a, ax⟩ := axes etch
  exact fits_interior e sm (BettiMarkingLaws.solid c0) (BettiMarkingLaws.solid c')
    fin ax (pullN_onto e 1) frame

theorem free_compact [Mixed] [LogFam.EvalFacts] [MumfordTate.FrameMixed] [BettiMarkingLaws]
    [Betti.AnRegular] {ι : Type} [Fintype ι] {t : ι → H.A} (etch : Etched t)
    [Module.Free H.A ((single A).HN 1)] :
    ∃ (l : ℕ) (k : Marking H (Fin l) (single A) 1)
      (b : Basis (Fin l) H.A ((single A).HN 1)) (R : Panel 2 H (Fin l)),
      k.Lattice ∧ k.DefinesPeriodFrame b R ∧ R.Integral ∧ R.BettiIntegral ∧ R.Sound := by
  have c : Compatible (single A) := Compatible.single (SnPair.compact A)
  obtain ⟨l,k,hk⟩ := BettiMarkingLaws.lattice H (BettiMarkingLaws.solid c) 1
  obtain ⟨b⟩ := LogModel.frame c k
  obtain ⟨R,hR,snd⟩ := compact_panel A k b
  obtain ⟨ai,bi⟩ := BettiMarkingLaws.integral hR.toDefinesRail.toDefinesArithmeticTransport hk
  exact ⟨l,k,b,R,hk,hR,ai,bi,snd (compact_fits A etch hR)⟩

end

end JSP1045.Prym
#print axioms JSP1045.Prym.free_compact
