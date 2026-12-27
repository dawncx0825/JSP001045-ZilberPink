import JSP1045.PrymUniformLog
import JSP1045.PrymAxisLift
import JSP1045.PrymLimitDescent

/-! The global turn determines the untwisted limit at every mark.
This also records the rational row giving the quotient in these coordinates. -/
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

theorem Axes.origin (good : V.Good) (s : J.Mark) {M : Matrix m n ℂ}
    (Y : Bank.ImageAt b (o.pt (J.loc s)) V M) :
    ∃ U : GL n ℚ, Tendsto (fun z => waveUnit Y.N (-z) * GeneralLinearGroup.map η U *
      V.P (A.a s z)) Jacobi.high (𝓝 Y.C) := by
  have t : o.pt (J.loc s) b.t = 0 := by change J.loc s (o.ψ b.t) = 0;rw [A.zero,map_zero]
  obtain ⟨D⟩ := coordinates b t (c := 1) (by simp)
  obtain ⟨a,ha⟩ := D.lift
  obtain ⟨L,-,-,-⟩ := Fan.vertical D
  obtain ⟨U,u⟩ := match_disk good t ha (A.pos s) (p := A.a s)
    (fun z hz => (A.fibre s hz).1) (fun z hz => (A.lift s z hz).2)
  refine ⟨Y.faces.mark (L.canonical ha t) * U,?_⟩
  apply (FaceLimit.half_plane L Y.faces Y.nil ha t).congr'
  filter_upwards [u] with z hz
  simp only [hz,map_mul,mul_assoc]

lemma Axes.transported (good : V.Good) (s : J.Mark) {M : Matrix m n ℂ}
    (Y : Bank.ImageAt b (o.pt (J.loc s)) V M) (T : GL n ℂ)
    (p : ∀ z, ‖Puiseux.q z‖ < r s → (V.P (A.a s (z+1))).val = T.val * (V.P (A.a s z)).val) :
    IsNilpotent (nilLog T) ∧ NormedSpace.exp (nilLog T) = T.val ∧
    ∃ (G : GL n ℂ) (Q : Matrix m n ℚ), Q.map η * G.val = M ∧
      Tendsto (fun z => wave (nilLog T) (-z) * (V.P (A.a s z)).val) Jacobi.high (𝓝 G.val) := by
  obtain ⟨U,u⟩ := A.origin good s Y
  let G := GeneralLinearGroup.map η U
  have e := turn_of_high Y.nil (P := fun z => V.P (A.a s z)) (T := T)
    ((small (A.pos s)).mono fun z hz => Units.ext (p z hz)) u
  obtain ⟨h,d,w⟩ := transport_wave Y.nil e
  refine ⟨h,d,G⁻¹ * Y.C,Y.β * U.val,?_,?_⟩
  · rw [Matrix.map_mul,Units.val_mul]
    change Y.β.map η * G.val * (G⁻¹.val * Y.C.val) = _
    rw [Matrix.mul_assoc,← Matrix.mul_assoc G.val,Units.mul_inv,Matrix.one_mul,Y.comparison]
  have v : Tendsto (fun z => waveUnit (nilLog T) (-z) * V.P (A.a s z)) Jacobi.high
      (𝓝 (G⁻¹ * Y.C)) := by
    apply (tendsto_const_nhds.mul u).congr'
    exact .of_forall fun z => by beta_reduce;rw [← w];simp only [G,mul_assoc]
  exact (Units.continuous_val.tendsto _).comp v

end JSP1045.Prym.Disk
#print axioms JSP1045.Prym.Disk.Axes.transported
