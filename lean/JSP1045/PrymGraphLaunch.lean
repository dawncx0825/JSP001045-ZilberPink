import JSP1045.PrymGraphWeak
import JSP1045.PrymGraphDiagram

/-! Once the unit is supplied on an étale refinement of the arithmetic
cover, the generic comparison gives the whole diagram. -/
noncomputable section
set_option maxHeartbeats 490000
namespace JSP1045.Prym.Graph
open Matrix Function OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Groups
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent HodgeMetric
open Lattice.Chart LegendreFamily FlagGeneration.CurveDetection Near Cusp
local notation "K" => ℚ_[2]
local notation "ρ" => algebraMap ℚ K
variable [Current] [HorizontalClosure] {S T U : Hall} {b : CurveInduction S} {o : Hom T b.Y.H}
    {f : Pass T S} {W : Coeff (H b) Ix}
    {n m k l : Type} [DecidableEq n] [Fintype n] [Fintype m] [DecidableEq m]
    [Fintype k] [DecidableEq k] [Fintype l] [DecidableEq l]
    {V : Coeff (H b) n} (R : Model b V)
    {A : T.Mark → Matrix m (n × Ix) ℂ}
    (G : Bank.Rows (b := b) o (R.pair W) A)
    (r : b.x.comp o = f.toHom) (Z : ClockRows b o G.zero W)
    (a : MarkedRay (H b) (Bank.basicEdge b o G.zero) (T.loc T.zero).toRingHom)

variable {J : Hall}

theorem launch [GeometricPeriods.Tin] (F : G.Frame) (M : Panel 2 J l) (v : Pass T J)
    (gv : V.Good) (sx : F.panel.Sound)
    (sy : M.Sound) (P : Matrix n n ℚ) (sq : P * P = 0)
    (p : (V.tr _ _ a.inertia).val = 1 + P.map ρ)
    {i : Matrix n k ℚ} {j : Matrix l k ℚ} {B : (n → ℚ) → (l → ℚ) → Prop}
    (e : ∀ v w, B v w ↔ ∃ x, i *ᵥ x = v ∧ j *ᵥ x = w)
    (inj : Injective i.mulVec) (sur : Surjective j.mulVec)
    (sh : ∀ x y, (x,y) ∈ spanGraph B → ∀ t : K, (x + t • (logMat V a *ᵥ x),y) ∈ spanGraph B)
    (g : Pass U T) (pg : g.Pointed) (dg : HallTile.DenseFinite g) (eg : g.ψ.Etale)
    (act : Acts a V (M.pull v).toArithmeticSystem (fun x y => (x,y) ∈ spanGraph B) g pg)
    (col : WeakColumns R G r Z a F (M.pull v) i j)
    (unit : ∀ (D : Hall) (w : Pass D T) (pw : w.Pointed), HallTile.DenseFinite w → w.ψ.Etale →
      Acts a V (M.pull v).toArithmeticSystem (fun x y => (x,y) ∈ spanGraph B) w pw →
      EventuallyUnit (F.panel.pull w))
    (tate : HasTate F.panel) : DirectDiagram F.panel M v := by
  obtain ⟨D,t,pt,ot,d,Q,b,c,mb,ec⟩ :=
    assemble_weak R G r Z a F (M.pull v) gv sx (sy.pull v) P sq p e inj sur sh g pg act col
  have df := dg.comp (HallTile.DenseFinite.principal ot)
  have et := ReturnBounds.etale_comp eg ot.etale
  refine direct df et ⟨d,Q,b,c,mb,ec⟩ (unit D _ (pg.comp pt) df et ?_) tate
  intro q x y h
  rw [based_comp pg pt]
  exact act _ x y h

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.launch
