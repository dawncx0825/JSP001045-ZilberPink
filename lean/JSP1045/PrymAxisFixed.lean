import JSP1045.PrymAxisContinuous

/-! Recover one constant rational matrix from a continuous comparison
on the connected marking space. -/
noncomputable section
set_option maxHeartbeats 450000
namespace JSP1045.Prym.Disk
open Matrix OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Groups
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients HodgeMetric Transport
open Lattice.Chart Coordinates Filter _root_.Topology Set
open scoped Matrix.Norms.Elementwise
local notation "η" => algebraMap ℚ ℂ
variable {S J : Hall} {b : CurveInduction S} [Fintype b.ι]
    {o : Hom J b.Y.H} {r : J.Mark → ℝ}
    {n m : Type} [DecidableEq n] [Fintype n] {V : Coeff (H b) n}
    (A : Axes b o r)

theorem Axes.fixed [Fintype m] (good : V.Good) {M : J.Mark → Matrix m n ℂ}
    (c : Continuous M) (R : ∀ s, Bank.ImageAt b (o.pt (J.loc s)) V (M s)) :
    ∃ (E : Extension A V) (Q : Matrix m n ℚ), ∀ s, Q.map η * (E.F s 0).val = M s := by
  obtain ⟨E,h⟩ := A.extend good M R
  choose Q q using h
  let f s := (Q s).map η
  have hc : Continuous f := by
    have he : Continuous (fun s => (E.F s 0)⁻¹.val) := Units.continuous_val.comp (E.cont good).inv
    refine (c.matrix_mul he).congr fun s => ?_
    change M s * (E.F s 0)⁻¹.val = _
    rw [← q,Matrix.mul_assoc,Units.mul_inv,Matrix.mul_one]
  have r : f '' univ ⊆ range (fun U : Matrix m n ℚ => U.map η) := by
    rintro _ ⟨u,_,rfl⟩
    exact ⟨_,rfl⟩
  have : Countable (Matrix m n ℚ) := inferInstanceAs (Countable (m → n → ℚ))
  have e := (countable_range _).isTotallyDisconnected _ r
    (isPreconnected_univ.image f hc.continuousOn)
  refine ⟨E,Q J.zero,fun s => ?_⟩
  have w : (Q J.zero).map η = (Q s).map η := e ⟨J.zero,mem_univ _,rfl⟩ ⟨s,mem_univ _,rfl⟩
  rw [w,q]

end JSP1045.Prym.Disk
#print axioms JSP1045.Prym.Disk.Axes.fixed
