import JSP1045.PrymGraphRealizes
import JSP1045.PrymGraphDynamics
import JSP1045.PrymGraphActors
import JSP1045.PrymDirectDiagram

/-! Convert the two arithmetic comparison identities and the geometric
columns into the graph of an actual subquotient on a common cover. -/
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

omit [HorizontalClosure] [Fintype m] [DecidableEq m] in
lemma square_reverse (P : Matrix n n ℚ) (sq : P * P = 0)
    (p : (V.tr _ _ a.inertia).val = 1 + P.map ρ) :
    logMat V a * logMat V a = 0 := by
  have nP : P.map ρ * P.map ρ = 0 := by rw [← Matrix.map_mul,sq,Matrix.map_zero _ (map_zero _)]
  have h : logMat V a = -P.map ρ := by
    symm
    rw [logMat,eq_sub_iff_add_eq]
    apply mat_cancel_right (msurj_gl (V.tr _ _ a.inertia))
    rw [Units.inv_mul,p,Matrix.add_mul,Matrix.one_mul,Matrix.neg_mul,Matrix.mul_add,
      Matrix.mul_one,nP]
    abel
  rw [h,neg_mul_neg,nP]

def Columns (F : G.Frame) (M : Panel 2 T l) (i : Matrix n k ℚ) (j : Matrix l k ℚ) : Prop :=
  ∀ u : Ix → ℚ, (Z.img T.zero).row (Bank.basicArc r a) *ᵥ u = 1 →
    let L := (G.img T.zero).row (Bank.basicArc r a) * column n u
    Bijective L.mulVec → Realizes F.panel M (L*i) j

theorem assemble (F : G.Frame) (M : Panel 2 T l) (gv : V.Good) (sx : F.panel.Sound)
    (sy : M.Sound) (P : Matrix n n ℚ) (sq : P * P = 0)
    (p : (V.tr _ _ a.inertia).val = 1 + P.map ρ)
    {i : Matrix n k ℚ} {j : Matrix l k ℚ} {B : (n → ℚ) → (l → ℚ) → Prop}
    (e : ∀ v w, B v w ↔ ∃ x, i *ᵥ x = v ∧ j *ᵥ x = w)
    (inj : Injective i.mulVec) (sur : Surjective j.mulVec)
    (sh : ∀ x y, (x,y) ∈ spanGraph B → ∀ t : K, (x + t • (logMat V a *ᵥ x),y) ∈ spanGraph B)
    (g : Pass U T) (pg : g.Pointed)
    (act : Acts a V M.toArithmeticSystem (fun x y => (x,y) ∈ spanGraph B) g pg)
    (col : Columns R G r Z a F M i j) :
    ∃ (d : FI) (Q : Panel 2 U d) (b : Q.Map (F.panel.pull g)) (c : Q.Map (M.pull g)),
      b.Mono ∧ c.Epi := by
  obtain ⟨u,hu,bi,h⟩ := Z.column_dynamics r a R G gv (square_reverse R G a P sq p)
  obtain ⟨Q,b,c,mb,ec⟩ := common sx sy e inj sur bi.1
    (fun q => (V.tr _ _ (a.up a q)).val) _ sh h (col u hu bi) g pg act
  exact ⟨FI.of k,Q,b,c,mb,ec⟩

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.assemble
