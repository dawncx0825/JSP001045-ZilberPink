import JSP1045.PrymRowUnique
import JSP1045.PrymBankTransport

/-! At a point a single rational quotient of the limit produces the
unique rational comparison matrix along every arc. -/
noncomputable section
set_option maxHeartbeats 300000
namespace JSP1045.Prym.Bank
open Matrix OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent HodgeMetric
open Lattice.Chart Filter _root_.Topology Set
open scoped unitInterval Matrix.Norms.Elementwise
local notation "η" => algebraMap ℚ ℂ
local notation "tail" => 𝓝[>] (0:I)
variable {S J : Hall} {b : CurveInduction S} {o : Hom J b.Y.H}
    {z : o.ψ b.t = 0} {x : J.Pt}
    {n m : Type} [DecidableEq n] [Fintype n] {V : Coeff (H b) n}

structure ImageAt (b : CurveInduction S) (y : b.Y.Pt) (V : Coeff (H b) n)
    (A : Matrix m n ℂ) where
  N : Matrix n n ℂ
  C : GL n ℂ
  β : Matrix m n ℚ
  nil : IsNilpotent N
  faces : FaceLimit b y V.P N C
  kill : β.map η * N = 0
  comparison : β.map η * C.val = A

namespace ImageAt
variable {A : Matrix m n ℂ} (R : ImageAt b (o.pt x) V A) (v : Arc b o z x)

def row := R.β * (R.faces.mark v.approach).val

theorem cmp : Tendsto (fun i => (R.row v).map η * (V.P (v.lift i)).val) tail (𝓝 A) :=
  by
    have e := R.faces.project v.approach R.nil R.β R.kill
    rw [R.comparison] at e
    exact e

theorem unique (B : Matrix m n ℚ)
    (t : Tendsto (fun i => B.map η * (V.P (v.lift i)).val) tail (𝓝 A)) :
    R.row v = B := by
  have r : Regular (V.P ∘ v.lift) v.ray.z tail :=
    ⟨_,R.nil,_,_,R.faces.limit v.approach⟩
  exact r.row_unique (R.cmp v) t

theorem onto (p : Function.Surjective R.β.mulVec) : Function.Surjective (R.row v).mulVec := by
  intro u
  obtain ⟨w,hw⟩ := p u
  refine ⟨(R.faces.mark v.approach)⁻¹.val *ᵥ w,?_⟩
  rw [row,mulVec_mulVec,Matrix.mul_assoc,Units.mul_inv,Matrix.mul_one,hw]

end ImageAt
end JSP1045.Prym.Bank
#print axioms JSP1045.Prym.Bank.ImageAt.unique
#print axioms JSP1045.Prym.Bank.ImageAt.onto
