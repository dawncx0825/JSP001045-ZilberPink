import JSP1045.SliceIntegral
import JSP1045.SliceFinal
import JSP1045.PrymDetectorProof

/-! A reduction with no curve selection, gauge or base-change
hypotheses. The degeneration input refers only to affine curves. -/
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

attribute [local instance high] RemainingTests._proof_1
attribute [local instance] Tangent.Edge.current
def GrowthOnChart (P : SNC H.A) (y : Option (Fin 1) → (SFT.base (Sp H.A) ⟶ P.U)) : Prop :=
  ∀ (L : Hall) (g : Pass L H) (Q : SNC L.A)
    (z : Option (Fin 1) → (SFT.base (Sp L.A) ⟶ Q.U)) (a : Cart (Sp.map g.ψ) Q.U P.U)
    (n : ℕ) (m : Marking L (Fin n) (Q.U.markCell z) 1)
    (dR : Basis (Fin n) L.A ((Q.U.markCell z).HN 1)) (V : Panel 2 L (Fin n)),
    g.Principal → (∀ i, (Cart.base _).Comm a (z i) (y i)) →
    m.Lattice → m.DefinesPeriodFrame dR V → V.Integral → V.BettiIntegral →
    (V.Sound → PanelGrowth.SemiBound L (PanelGrowth.frameSize V.P)) 
def GrowthTest : Prop :=
  ∀ (J : Hall) (Q : SNC J.A) (y : Option (Fin 1) → (SFT.base (Sp J.A) ⟶ Q.U)),
    Complex.I ∈ J.E → Function.Injective J.a.toRingHom →
    ∀ (G : AGp (Sp ℂ)) (d : G.SemiData) (x : Points d),
      PresentsAt d Q y J.a x → GrowthOnChart Q y

def WeightTest : Prop :=
  ∀ (L : Hall) (Q : SNC L.A), FrobWeight.GeometricTest Q

theorem realize_arithmetic (test : CurveBoundaryTest)
    {G : AGp (Sp ℂ)} {d : G.SemiData} {x : Points d}
    (pres : PresentsAt d P y H.a x) (inj : Function.Injective H.a.toRingHom)
    {L : Hall} (g : Pass L H) (pg : g.Principal)
    {Q : SNC L.A} {z : Option (Fin 1) → (SFT.base (Sp L.A) ⟶ Q.U)}
    (a : Cart (Sp.map g.ψ) Q.U P.U) (hz : ∀ i, (Cart.base _).Comm a (z i) (y i))
    {K : Hall} (u : Pass K L) {J : Hall} (f : Pass J K)
    (pu : u.Principal) (fin : f.ψ.Finite) (surj : Function.Surjective f.lift) :
    ∃ (B : Hall) (e : Pass B J), DenseFinite e ∧ SliceAt (Q.U.markCell z) (u.comp (f.comp e)) := by
  have df := (DenseFinite.principal pu).comp (DenseFinite.cover fin surj)
  obtain ⟨C,v,pv,ic,hc⟩ := curves_over pres inj g pg a hz (u.comp f) df
  obtain ⟨B,e,de,src⟩ := hc.to_slice ic test
  exact ⟨B,v.comp e,(DenseFinite.principal pv).comp de,src⟩

set_option maxHeartbeats 680000 in
theorem semi_from_curves (live : Availability.Live) (bound : GrowthTest)
    (weight : WeightTest) (test : CurveBoundaryTest) : SemiabelianTarget := by
  let := Prym.curve_criterion
  apply semi_from_slices live
  intro H P y hi inj G d x pres L g Q z a n m dR V pg comm lat frame int bet
  exact ⟨bound H P y hi inj G d x pres L g Q z a n m dR V pg comm lat frame int bet,
    weight L Q,fun _ _ u _ f pu _ fin surj =>
      realize_arithmetic test pres inj g pg a comm u f pu fin surj⟩

end JSP1045.HallTile
#print axioms JSP1045.HallTile.realize_arithmetic
#print axioms JSP1045.HallTile.semi_from_curves
