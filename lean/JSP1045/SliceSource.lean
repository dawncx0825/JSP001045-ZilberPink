import JSP1045.SlicePull
import JSP1045.SliceGauge
import JSP1045.DenseArithmetic

/-! A geometric source for a dense family. The degeneration is required
only for the auxiliary relative cohomology panel. -/
noncomputable section
namespace JSP1045.HallTile
open AlgebraicGeometry CategoryTheory Function Module Matrix
open OAI.NumberTheory.Transcendence Cell Groups PeriodBounds GeometricFamilies MarkedSystems Geo SFT
open OAI.AlgebraicGeometry.ZilberPink Period DegreeEstimates Jacobi.PeriodGeneration
open Jacobi Coefficients FlagGeneration FlagRealization CurveDetection
open BettiFrame.Family PanelGauge
attribute [local instance] Tangent.Edge.current

variable {H J K L : Hall} {i : FI} {n : Type} [Fintype n] [DecidableEq n]

def BoundarySource {l : FI} (M : Panel 2 K l) : Prop :=
  ∃ (k : FI) (Y : Panel 2 K k) (b : CurveInduction K)
    (a r : FI) (_ : Nonempty a) (_ : Nonempty r) (N : Coeff b.star.U.H (a × r)),
    Prym.Framed Y ∧ Prym.Smoothing Y b N ∧ Prym.Extract Y M

set_option maxHeartbeats 1100000 in
def SliceAt (X : Cell (SchFT L.A)) (v : Pass K L) : Prop :=
  ∃ (T U : SchFT K.A) (z : Option (Fin 1) → (SFT.base (Sp K.A) ⟶ T))
    (x : Option (Fin 1) → (SFT.base (Sp K.A) ⟶ U))
    (a : Along (T.markCell z) X (Sp.map v.ψ))
    (b : U ⟶ T) (t : K.Mark) (l : FI)
    (k : Marking K l (U.markCell x) 1)
    (d' : Basis l K.A ((U.markCell x).HN 1)) (M : Panel 2 K l),
    a.IsCart ∧ (∀ i, x i ≫ b = z i) ∧ PathConnectedSpace (U.pt (K.seat (K.loc t))) ∧
    Injective (pullB (K.seat (K.loc t)) ℚ 1 (singleMap b)) ∧
    k.DefinesPeriodFrame d' M ∧ BoundarySource M

theorem measured_cover {k : FI} {W : Panel 2 J k} {g : Pass K J}
    (dg : DenseFinite g) (h : Prym.MeasuredOnOpen (W.pull g)) : Measured W := by
  obtain ⟨A,e,p,b⟩ := h
  refine ⟨A,g.comp e,dg.comp (DenseFinite.principal p),?_⟩
  rw [Panel.pull_comp]
  exact b

variable [Geo.Mixed] [LogFam.EvalFacts] [BettiMarkingLaws] [ConnectingMapLaws]
    [MetricVelocity.Rules] [CurveCriterion]

set_option maxHeartbeats 1050000 in
theorem measured_of_slice {X : Cell (SchFT L.A)}
    {m : Marking L n X 1} {d : Basis n L.A (X.HN 1)} {V : Panel 2 L n}
    (cx : Compatible X) (hV : m.DefinesPeriodFrame d V) (hi : Complex.I ∈ L.E)
    (u : Pass H L) (C : GL n ℚ) (D : GL n H.A) (f : Pass J H)
    (v : Box (n := FI.of n) i ((panel (V.dual.pull u) C D).pull f)) (good : v.X.Good)
    (w : MumfordTate.WeightCondition v.X.plusTate)
    (g : Pass K J) (dg : DenseFinite g) (src : SliceAt X (u.comp (f.comp g))) :
    Measured v.X.V := by
  obtain ⟨T,U,z,x,a,b,t,l,k,d',M,ha,hb,con,inj,hS,k',Y,star,r,s,ne,ns,N,fr,sm,ext⟩ := src
  obtain ⟨q,mono⟩ := slice_after_pull cx hV hS (u.comp (f.comp g)) ha b hb t inj
  obtain ⟨p,mp⟩ := Prym.through_gauge u C D f g q mono
  exact measured_cover dg (sm.cover (f.le (u.le hi)) fr ext v good g p mp w)

end JSP1045.HallTile
#print axioms JSP1045.HallTile.measured_of_slice
