import JSP1045.PrymArcJointLimit
import JSP1045.PrymArcContinuous

/-! For a family with a common marked quotient row, pathwise
continuity of the projected period follows from the two-variable
untwisting at the center, without differentiating the row. -/
noncomputable section
set_option maxHeartbeats 285000
namespace JSP1045.Prym.Bank
open Matrix Function Filter _root_.Topology
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent HodgeMetric
open Lattice.Chart FlagGeneration.CurveDetection
open scoped unitInterval Matrix.Norms.Elementwise
local notation "η" => algebraMap ℚ ℂ
local notation "tail" => 𝓝[>] (0:I)
variable {n m : Type} [DecidableEq n] [Fintype n] [Fintype m]
    {S J : Hall} {b : CurveInduction S} {o : Hom J b.Y.H}
    {V : Coeff (H b) n} {z : o.ψ b.t = 0}
    {x : I → J.Pt} (v : ∀ s, Arc b o z (x s))
    {A : I → Matrix m n ℂ} (R : ∀ s, ImageAt b (o.pt (x s)) V (A s))

theorem period_cont (h : Across v) (row : ∀ i j, (R i).row (v i) = (R j).row (v j)) :
    Continuous A := by
  have basis := nhdsGT_basis_Ioc_of_exists_gt ⟨(1:I),zero_lt_one⟩
  have := basis.neBot_iff.mpr (fun h => Set.nonempty_Ioc.mpr h)
  apply continuous_iff_continuousAt.mpr
  intro a
  let P (p : I × I) := ((R a).row (v a)).map η * (V.P ((v p.1).lift p.2)).val
  have c : Continuous (fun X : GL n ℂ => (R a).β.map η * X.val) :=
    continuous_const.matrix_mul Units.continuous_val
  have t : Tendsto P ((𝓝 a) ×ˢ tail) (𝓝 (A a)) := by
    have f := (c.tendsto _).comp ((R a).joint v h)
    rw [Function.comp_def] at f
    change Tendsto _ _ (𝓝 ((R a).β.map η * (R a).C.val)) at f
    rw [(R a).comparison] at f
    apply f.congr
    rintro ⟨i,j⟩
    have fix (u : ℂ) : (R a).β.map η * (waveUnit (R a).N u).val = (R a).β.map η := by
      change (R a).β.map η * wave (R a).N u = _
      rw [wave,exp_fixed_iff ((R a).nil.smul _),Matrix.mul_smul,(R a).kill,smul_zero]
    simp only [P,Units.val_mul,← Matrix.mul_assoc,fix,ImageAt.row,Matrix.map_mul]
    rfl
  intro U hU
  obtain ⟨W,w,closed,sub⟩ := exists_mem_nhds_isClosed_subset hU
  obtain ⟨f,hf,g,hg,k⟩ := eventually_prod_iff.mp (t.eventually w)
  change ∀ᶠ s in 𝓝 a, A s ∈ U
  filter_upwards [hf] with s hs
  apply sub
  refine closed.mem_of_tendsto ((R s).cmp (v s)) ?_
  filter_upwards [hg] with i hi
  rw [← row a s]
  exact k hs hi

end JSP1045.Prym.Bank
#print axioms JSP1045.Prym.Bank.period_cont
