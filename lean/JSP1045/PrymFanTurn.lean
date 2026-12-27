import JSP1045.PrymFanRadial
import JSP1045.PrymDiskVertical

/-! A face marking intertwines monodromy and the exponential of the
residue. Use independence of the marking for the translated line. -/
noncomputable section
set_option maxHeartbeats 310000
namespace JSP1045.Prym.FaceLimit
open Matrix OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent HodgeMetric
open Lattice.Chart Disk Disk.Coordinates Filter _root_.Topology Set
open scoped unitInterval
local notation "η" => algebraMap ℚ ℂ
local notation "tail" => 𝓝[>] (0:I)
variable {S : Hall} {b : CurveInduction S} {y : b.Y.Pt}
    {n : Type} [DecidableEq n] [Fintype n] {V : Coeff (H b) n}
    {N : Matrix n n ℂ} {C : GL n ℂ} (h : FaceLimit b y V.P N C)

include h in
theorem read_turn [Fintype b.ι] {c : b.Y.A} {D : Coordinates b y c}
    {a : D.W → ℂ → (H b).Mark} (ha : D.Lifts a)
    (hy : y b.t = 0) (nil : IsNilpotent N) (good : V.Good) :
    ∃ (T U : GL n ℂ) (z : I → ℂ), Meridian V.toArithmeticSystem (a D.center) T ∧
      Groups.IsRationalPoint ℚ U.val ∧ U * T = waveUnit N 1 * U ∧
      Tendsto z tail Coefficients.high ∧
      Tendsto (fun i => waveUnit N (-z i) * U * V.P (a D.center (z i))) tail (𝓝 C) := by
  obtain ⟨L,w,d,l⟩ := Fan.vertical D
  obtain ⟨B,t⟩ := common_turn D.pos V good a (fun x z hz => (ha x z hz).1) ha.step
  let T := GeneralLinearGroup.map η B
  let U := GeneralLinearGroup.map η (h.mark (L.canonical ha hy))
  have e (z : ℂ) (hz : ‖Puiseux.q z‖ < D.δ) :
      V.P (a D.center (z+1)) = T * V.P (a D.center z) := Units.ext (t _ _ hz)
  have m : Meridian V.toArithmeticSystem (a D.center) T := by
    refine ⟨(small D.pos).mono fun z hz => (ha.fibre _ hz).1,?_⟩
    filter_upwards [small D.pos] with z hz
    refine ⟨ha.step _ _ hz,mul_right_cancel (b := V.P (a D.center z)) ?_⟩
    exact (good.P_eq _ _ (ha.step _ _ hz)).symm.trans (e _ hz)
  have k : Tendsto (fun i => waveUnit N (-L.u i) * U * V.P (a D.center (L.u i)))
      tail (𝓝 C) := by
    apply (h.limit (L.canonical ha hy)).congr
    intro i
    change waveUnit N (-(L.u i + L.d i)) * U * V.P (a (L.w i) (L.u i)) = _
    rw [w,d,add_zero]
  refine ⟨T,U,L.u,m,Groups.isRationalPoint_matrix_iff_range.mpr ⟨_,rfl⟩,?_,l,k⟩
  have basis := nhdsGT_basis_Ioc_of_exists_gt ⟨(1:I),zero_lt_one⟩
  have := basis.neBot_iff.mpr (fun h => Set.nonempty_Ioc.mpr h)
  apply frame_unique nil (P := fun i => V.P (a D.center (L.u i)))
    (z := fun i => L.u i + 1) (l := tail) (C := C)
  · have lim := h.limit (L.next.canonical ha hy)
    rw [← Fan.Line.mark_eq L L.next h nil ha hy] at lim
    apply lim.congr'
    filter_upwards [l.eventually (small D.pos)] with i hi
    change waveUnit N (-(L.u i + 1 + L.d i)) * U * V.P (a (L.w i) (L.u i + 1)) = _
    rw [w,d,add_zero,e _ hi,mul_assoc,mul_assoc,mul_assoc]
  apply k.congr
  intro i
  have j : waveUnit N (-(L.u i + 1)) * waveUnit N 1 = waveUnit N (-L.u i) := by
    apply Units.ext
    change wave N _ * wave N _ = wave N _
    rw [← wave_add,neg_add_rev,add_right_comm,neg_add_cancel,zero_add]
  rw [← mul_assoc _ (waveUnit N 1),j]

end JSP1045.Prym.FaceLimit
#print axioms JSP1045.Prym.FaceLimit.read_turn
