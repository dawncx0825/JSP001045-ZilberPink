import JSP1045.PrymDivClockUniversal
import JSP1045.PrymArcArithmetic
import JSP1045.PrymArcTurn
import JSP1045.PrymClockLimit

/-! Comparison on every marked arc at a given point. The scalar twist
is chosen once for the entire smoothing. -/
noncomputable section
set_option maxHeartbeats 320000
namespace JSP1045.Prym
open Matrix OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent HodgeMetric
open Lattice.Chart Filter _root_.Topology
open LegendreFamily
open scoped unitInterval Matrix.Norms.Elementwise
local notation "η" => algebraMap ℚ ℂ
local notation "ρ" => algebraMap ℚ ℚ_[2]
local notation "tail" => 𝓝[>] (0:I)

namespace Bank.ImageAt
variable [Current] {S J : Hall} {b : CurveInduction S} {o : Hom J b.Y.H}
    {z : o.ψ b.t = 0} {x : J.Pt}
    {n m : Type} [DecidableEq n] [Fintype n] [Fintype m] {V : Coeff (H b) n}
    {A : Matrix m n ℂ} (R : ImageAt b (o.pt x) V A)

theorem row_inertia (good : V.Good) (v : Arc b o z x) :
    (R.row v).map ρ * (V.tr _ _ v.inertia).val = (R.row v).map ρ := by
  have z : R.row v.once = R.row v := R.unique v.once _ (R.cmp v)
  have t := R.swap good.P_eq v v.once
  rw [z] at t
  exact t

end Bank.ImageAt

namespace Cusp
variable [Current] {S D : Hall} {b : CurveInduction S} {o : Hom D b.Y.H}
    {z : o.ψ b.t = 0} {s : D.Mark} {V : Coeff (H b) Ix}

def ClosedRows {S D : Hall} {b : CurveInduction S} (o : Hom D b.Y.H) (z : o.ψ b.t = 0)
    (s : D.Mark) {V : Coeff (H b) Ix}
    (R : Bank.ImageAt b (o.pt (D.loc s)) V (tatePeriod • row)) : Prop :=
  ∀ (v w : Bank.Arc b o z (D.loc s)) (q : D.Route (D.loc s) (D.loc s)),
    ((Panel.tate 2 D (-1)).tr s s q).val * (R.row v).map ρ =
      (R.row w).map ρ * (V.tr _ _ (v.up w q)).val

theorem closed_rows (good : V.Good)
    (R : Bank.ImageAt b (o.pt (D.loc s)) V (tatePeriod • row))
    (a : Bank.Arc b o z (D.loc s)) (β : Matrix Unit Ix ℚ)
    (lim : Tendsto (fun i => β.map η * (V.P (a.lift i)).val) tail
      (𝓝 (((Panel.tate 2 D (-1)).P s).val * (dRow D).map (D.eval s))))
    (ar : ∀ q : D.Route (D.loc s) (D.loc s),
      ((Panel.tate 2 D (-1)).tr s s q).val * β.map ρ =
        β.map ρ * (V.tr _ _ (a.up a q)).val) :
    ClosedRows o z s R := by
  rw [tate_row] at lim
  have u := R.unique a β lim
  exact fun v w q => R.move good.P_eq R a v a w q _ (by rw [u]; exact ar q)

end Cusp

namespace MarkedSmoothing
open AlgebraicGeometry CategoryTheory SFT Cusp
variable [Current] {K : Hall} {X : SNC K.A} {ι : Type}
    {w : ι → (base (Sp K.A) ⟶ X.U)} {N : ℕ} (Z : MarkedSmoothing X w N)

abbrev clockPanel (F : Factor Z.J) :=
  (F.pull (Z.C.x.comp Z.C.star.loc)).coeff (Z.ell.pull Z.leg)

theorem clock_rows (n : Cusp.Normalized Z.ell) :
    ∃ F : Factor Z.J, ∀ (D : Hall) (g : Pass D Z.J) (o : Hom D Z.C.Y.H)
      (z : o.ψ Z.C.t = 0), Z.C.x.comp o = g.toHom → ∀ s : D.Mark,
      ∃ R : Bank.ImageAt Z.C.toCurveInduction (o.pt (D.loc s)) (Z.clockPanel F)
          (tatePeriod • Cusp.row),
        Function.Surjective R.β.mulVec ∧ R.N ≠ 0 ∧ R.N^2 = 0 ∧ Cusp.ClosedRows o z s R ∧
        ∀ v : Bank.Arc Z.C.toCurveInduction o z (D.loc s),
          (R.row v).map ρ * ((Z.clockPanel F).tr _ _ v.inertia).val = (R.row v).map ρ := by
  obtain ⟨F,m⟩ := n.all_basic (b := Z.C.toCurveInduction) Z.spec.good Z.leg Z.pull le_rfl
  obtain ⟨T,C,β,nz,nil,kill,period,face⟩ := Z.clock_limit n
  have good : (Z.clockPanel F).Good := Factor.good _ (Z.spec.good.pull Z.leg)
  refine ⟨F,fun D g o z r s => ?_⟩
  obtain ⟨a,γ,_,lim,ar,_⟩ := m D g o z r s
  have zero : o.pt (D.loc s) Z.C.t = 0 := by
    change D.loc s (o.ψ Z.C.t) = 0
    rw [z,map_zero]
  let R : Bank.ImageAt Z.C.toCurveInduction (o.pt (D.loc s)) (Z.clockPanel F)
      (tatePeriod • Cusp.row) :=
    ⟨_,C,β,⟨2,nil⟩,face _ zero,kill,period⟩
  exact ⟨R,row_surjective period,nz,nil,closed_rows good R a γ lim ar,R.row_inertia good⟩

end MarkedSmoothing
end JSP1045.Prym
#print axioms JSP1045.Prym.MarkedSmoothing.clock_rows
