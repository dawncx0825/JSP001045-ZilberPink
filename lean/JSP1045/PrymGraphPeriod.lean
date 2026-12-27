import JSP1045.PrymGraphLift
import JSP1045.PrymFilUnit

/-! Use the top de Rham column of the clock on every Prym generator,
with the original relative panel as second summand. -/
noncomputable section
set_option maxHeartbeats 390000
namespace JSP1045.Prym.Graph
open Matrix Function OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Groups
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent HodgeMetric
open Lattice.Chart LegendreFamily FlagGeneration.CurveDetection Cusp TwoStep
local notation "η" => algebraMap ℚ ℂ
local notation "ρ" => algebraMap ℚ ℚ_[2]
variable [Current] {S T : Hall} {b : CurveInduction S} {o : Hom T b.Y.H}
    {f : Pass T S} {W : Coeff (H b) Ix}
    {n m l k : Type} [DecidableEq n] [Fintype n] [Fintype m] [DecidableEq m]
    [Fintype l] [DecidableEq l]
    {V : Coeff (H b) n} (R : Model b V)
    {A : T.Mark → Matrix m (n × Ix) ℂ}
    (G : Bank.Rows (b := b) o (R.pair W) A)
    (r : b.x.comp o = f.toHom) (Z : ClockRows b o G.zero W)
    {s : T.Mark} (a : Bank.Arc b o G.zero (T.loc s))
    (F : G.Frame) (M : Panel 2 T l) (D : Matrix n k T.A) (E : Matrix l k T.A)

def panelLeft : Matrix m k T.A :=
  Matrix.of fun x y => clockLift R G (Pass.id T) (fun i => D i y) F x

def combined : Matrix (m ⊕ l) k T.A := fromRows (panelLeft R G F D) E

lemma left_col (s : T.Mark) (y : k) :
    (F.panel.P s).val *ᵥ (fun i => T.eval s (panelLeft R G F D i y)) =
      A s *ᵥ vecTensor (fun i => T.eval s (D i y)) (Pi.single 0 1) :=
  clockLift_period R G (Pass.id T) (fun i => D i y) F s

theorem combined_formula (gv : V.Good) (P : Matrix n n ℚ) (sq : P * P = 0)
    (h : (V.tr _ _ a.inertia).val = 1 + P.map ρ)
    (chi : (H b).chi 2 a.inertia = 1)
    (u : Ix → ℚ) (hu : (Z.img s).row a *ᵥ u = 1)
    {N : Matrix n n ℂ} {C : GL n ℂ} (nil : IsNilpotent N)
    (lim : FaceLimit b (o.pt (T.loc s)) R.localCoeff.P N C) :
    let X := (lim.marked a.approach).val * D.map (T.eval s)
    let Y := (M.P s).val * E.map (T.eval s)
    let L := (G.img s).row a * Cusp.column n u
    ∃ c : ℂ, ((F.panel.sum M).P s).val * (combined R G F D E).map (T.eval s) =
      fromRows (L.map η * (X - c • (P.map η * X))) Y := by
  obtain ⟨c,hc⟩ := Z.lift_shear a R (G.img s) gv (G.ker s) P sq h chi u hu nil lim
  refine ⟨c,?_⟩
  rw [combined,fromRows_map,Panel.sum_P,glSum_val,fromBlocks_mul_fromRows,
    Matrix.zero_mul,Matrix.zero_mul,zero_add,add_zero]
  congr 1
  ext x y
  have e := (left_col R G F D s y).trans (hc (fun i => T.eval s (D i y)))
  exact congrFun e x

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.combined_formula
