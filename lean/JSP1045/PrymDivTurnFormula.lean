import JSP1045.PrymWeightTransport

/-! On a full projected row the weight filtration is obtained directly
from the powers of the rational turn operator. -/
noncomputable section
namespace JSP1045.Prym.Bank.ImageAt
open Matrix OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems MumfordTate.Spec
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent HodgeMetric Lattice.Chart
local notation "η" => algebraMap ℚ ℂ
local notation "ρ" => algebraMap ℚ ℚ_[2]
variable {n m : Type} [DecidableEq n] [Fintype n] [Fintype m]
    {S J : Hall} {b : CurveInduction S} {o : Hom J b.Y.H}
    {V : Coeff (H b) n} {x : J.Pt} {A : Matrix m n ℂ}
    {z : o.ψ b.t = 0}
    [Current] (R : ImageAt b (o.pt x) V A)
    (eq : ∀ s t e, V.P t = GeneralLinearGroup.map η (V.shift s t e) * V.P s)
    (v : Arc b o z x)

include eq in
theorem weight_formula (T : Matrix n n ℚ) (ht : (V.tr _ _ v.inertia).val = T.map ρ)
    (k : ℕ) :
    R.weight ((k : ℤ)-1) =
      (LinearMap.ker ((T.map η - 1)^k).mulVecLin).map ((R.row v).map η).mulVecLin := by
  let W (a : ℤ) := (LinearMap.ker ((T.map η - 1)^(a+1).toNat).mulVecLin).map
    ((R.row v).map η).mulVecLin
  have wm : Monotone W := by
    intro i j h
    apply Submodule.map_mono
    intro t ht'
    rw [LinearMap.mem_ker,mulVecLin_apply] at ht' ⊢
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show (i+1).toNat ≤ (j+1).toNat by omega)
    rw [hd,add_comm,pow_add,← mulVec_mulVec,ht',mulVec_zero]
  have w (k : ℕ) : W ((k : ℤ)-1) =
      (LinearMap.ker ((T.map η - 1)^k).mulVecLin).map ((R.row v).map η).mulVecLin := by
    unfold W
    rw [sub_add_cancel,Int.toNat_natCast]
  refine le_antisymm ?_ ((v.inertia_weight V eq R.faces R.nil R.β R.kill R.weight
    (fun _ => le_rfl) T ht).2 k)
  rw [← w]
  exact weight_le_of_turn R.nil R.β R.kill W wm (R.faces.mark v.approach) T
    (v.inertia_exp V eq R.faces R.nil T ht) (fun l => (w l).ge) _

end JSP1045.Prym.Bank.ImageAt
#print axioms JSP1045.Prym.Bank.ImageAt.weight_formula
