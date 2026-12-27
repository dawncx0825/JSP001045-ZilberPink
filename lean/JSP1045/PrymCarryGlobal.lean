import JSP1045.PrymCarryLocal
import JSP1045.PrymCarryPatch
import JSP1045.PrymSectionSystem

/-! Propagation of a rational full quotient from the basepoint to
the entire marking space, normalized by its arithmetic transport. -/
noncomputable section
set_option maxHeartbeats 360000
namespace JSP1045.Prym.Bank
open Matrix Function Filter _root_.Topology
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent HodgeMetric
open Lattice.Chart FlagGeneration.CurveDetection Set
open scoped unitInterval
local notation "η" => algebraMap ℚ ℂ
local notation "ρ" => algebraMap ℚ ℚ_[2]
variable [Current] {n m : Type} [DecidableEq n] [Fintype n] [Fintype m] [DecidableEq m]
    {S J : Hall} {b : CurveInduction S} {o : Hom J b.Y.H}
    {V : Coeff (H b) n} {z : o.ψ b.t = 0}
    (u : Arc b o z (J.loc J.zero)) (K : Matrix m n ℚ_[2])
    (eq : ∀ s t e, V.P t = GeneralLinearGroup.map η (V.shift s t e) * V.P s)
    (lim : CenterLimits b o V)

include eq lim in
theorem propagate (h : NormalRow u K V J.zero) (s : J.Mark) : NormalRow u K V s := by
  obtain ⟨g,e⟩ := (b.x.comp o).exists_pass
  have c : IsLocallyConstant (NormalRow u K V) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    obtain ⟨O,nb,q⟩ := patches e.symm u V x
    filter_upwards [pathComponentIn_mem_nhds nb] with y hy
    obtain ⟨p,hp⟩ := (show JoinedIn O x y from hy)
    obtain ⟨v,_,i,t⟩ := q p.toContinuousMap hp
    have l : NormalRow u K V (p 1) ↔ NormalRow u K V (p 0) :=
      normal_iff u K eq lim (v 1) (v 0) (i 1 0) (t 1 0)
    rw [p.source,p.target] at l
    exact propext l
  exact (c.apply_eq_of_preconnectedSpace J.zero s) ▸ h

def Fixed {A : J.Mark → Matrix m n ℂ} (R : Rows (b := b) o V A)
    (u : Arc b o R.zero (J.loc J.zero)) (K : Matrix m n ℚ_[2]) : Prop :=
  ∀ (s : J.Mark) (v : Arc b o R.zero (J.loc s)),
    ((R.img s).row v).map ρ * (V.tr _ _ (u.up v (J.rope s))).val = K

include eq lim in
theorem global_rows {B : Matrix m n ℂ} (Y : ImageAt b (o.pt (J.loc J.zero)) V B)
    (ep : Surjective Y.β.mulVec) (ker : (Y.β.map η).mulVecLin.ker = Y.N.mulVecLin.range)
    (z : o.ψ b.t = 0) :
    ∃ (A : J.Mark → Matrix m n ℂ) (R : Rows (b := b) o V A)
      (u : Arc b o R.zero (J.loc J.zero)) (K : Matrix m n ℚ_[2]), Fixed R u K ∧ A J.zero = B := by
  obtain ⟨g,e⟩ := (b.x.comp o).exists_pass
  obtain ⟨a⟩ := basic_exists o z (J.loc J.zero)
  let v := basicArc e.symm (x := J.loc J.zero) a
  let K := (Y.row v).map ρ
  have h : NormalRow v K V J.zero :=
    ⟨B,Y,ep,ker,fun w => by rw [J.rope_zero,Y.swap eq v w]⟩
  choose A R sur full k using propagate v K eq lim h
  refine ⟨A,⟨z,eq,R,sur,full⟩,v,K,k,?_⟩
  have c := k J.zero v
  rw [J.rope_zero,(R J.zero).swap eq v v] at c
  have q : (R J.zero).row v = Y.row v := Matrix.map_injective (algebraMap ℚ ℚ_[2]).injective c
  have basis := nhdsGT_basis_Ioc_of_exists_gt ⟨(1:I),zero_lt_one⟩
  have := basis.neBot_iff.mpr (fun h => Set.nonempty_Ioc.mpr h)
  have w := (R J.zero).cmp v
  rw [q] at w
  exact tendsto_nhds_unique w (Y.cmp v)

end JSP1045.Prym.Bank
#print axioms JSP1045.Prym.Bank.global_rows
