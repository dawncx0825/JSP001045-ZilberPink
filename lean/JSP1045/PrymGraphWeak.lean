import JSP1045.PrymGraphOpenRank
import JSP1045.PrymGraphAfter

/-! Form the common graph from generic comparisons. One additional
pointed principal chart suffices on the arithmetic cover. -/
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

def WeakColumns (F : G.Frame) (M : Panel 2 T l) (i : Matrix n k ℚ) (j : Matrix l k ℚ) : Prop :=
  ∀ u : Ix → ℚ, (Z.img T.zero).row (Bank.basicArc r a) *ᵥ u = 1 →
    let L := (G.img T.zero).row (Bank.basicArc r a) * column n u
    Bijective L.mulVec → Weak F.panel M (L*i) j

theorem assemble_weak [GeometricPeriods.Tin] (F : G.Frame) (M : Panel 2 T l) (gv : V.Good) (sx : F.panel.Sound)
    (sy : M.Sound) (P : Matrix n n ℚ) (sq : P * P = 0)
    (p : (V.tr _ _ a.inertia).val = 1 + P.map ρ)
    {i : Matrix n k ℚ} {j : Matrix l k ℚ} {B : (n → ℚ) → (l → ℚ) → Prop}
    (e : ∀ v w, B v w ↔ ∃ x, i *ᵥ x = v ∧ j *ᵥ x = w)
    (inj : Injective i.mulVec) (sur : Surjective j.mulVec)
    (sh : ∀ x y, (x,y) ∈ spanGraph B → ∀ t : K, (x + t • (logMat V a *ᵥ x),y) ∈ spanGraph B)
    (g : Pass U T) (pg : g.Pointed)
    (act : Acts a V M.toArithmeticSystem (fun x y => (x,y) ∈ spanGraph B) g pg)
    (col : WeakColumns R G r Z a F M i j) :
    ∃ (D : Hall) (p : Pass D U), p.Pointed ∧ p.Principal ∧
    ∃ (d : FI) (Q : Panel 2 D d) (b : Q.Map (F.panel.pull (g.comp p))) (c : Q.Map (M.pull (g.comp p))),
      b.Mono ∧ c.Epi := by
  obtain ⟨u,hu,bi,h⟩ := Z.column_dynamics r a R G gv (square_reverse R G a P sq p)
  obtain ⟨H,w,pw,op,hw⟩ := (col u hu bi).chart sx sy
  obtain ⟨D,t,pt,ot,j',pj,eq⟩ := Around.factor pw op g pg
  have d := hw.cover j' pj
  rw [← Panel.pull_comp,← Panel.pull_comp,eq] at d
  have ar : Acts a V M.toArithmeticSystem (fun x y => (x,y) ∈ spanGraph B) (g.comp t) (pg.comp pt) := by
    intro q x y hxy
    rw [based_comp pg pt]
    exact act _ x y hxy
  obtain ⟨Q,b,c,mb,ec⟩ := common_after sx sy e inj sur bi.1
    (fun q => (V.tr _ _ (a.up a q)).val) _ sh h (g.comp t) (pg.comp pt) d ar
  exact ⟨D,t,pt,ot,FI.of k,Q,b,c,mb,ec⟩

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.assemble_weak
