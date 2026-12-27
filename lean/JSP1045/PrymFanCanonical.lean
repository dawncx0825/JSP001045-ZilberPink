import JSP1045.PrymFanPath
import JSP1045.PrymLimitMark

/-! For any line the chosen lift on the logarithmic disk is an approach.
Two approaches with frequently identical lifts and logarithms have the
same rational limit marking. -/
noncomputable section
set_option maxHeartbeats 240000
namespace JSP1045.Prym
open Matrix OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent HodgeMetric
open Lattice.Chart Disk Disk.Coordinates Filter _root_.Topology Set Bank
open scoped unitInterval
variable {S : Hall} {b : CurveInduction S} {y : b.Y.Pt}
local notation "tail" => 𝓝[>] (0:I)
local notation "η" => algebraMap ℚ ℂ

lemma FaceLimit.frequent {n : Type} [DecidableEq n] [Fintype n]
    {P : (H b).Mark → GL n ℂ} {N : Matrix n n ℂ} {C : GL n ℂ}
    (h : FaceLimit b y P N C) (nil : IsNilpotent N)
    {p q : I → (H b).Mark} {z u : I → ℂ} (k : Approach b p z y) (j : Approach b q u y)
    (f : ∃ᶠ i in tail, p i = q i ∧ z i = u i) : h.mark k = h.mark j := by
  let l := tail ⊓ 𝓟 {i | p i = q i ∧ z i = u i}
  have : l.NeBot := frequently_iff_neBot.mp f
  refine Units.map_injective (Matrix.map_injective (algebraMap ℚ ℂ).injective) (show GeneralLinearGroup.map η (h.mark k) = GeneralLinearGroup.map η (h.mark j) from ?_)
  apply frame_unique (z := z) nil (P := P ∘ p) ((h.limit k).mono_left (show l ≤ tail from inf_le_left))
  apply ((h.limit j).mono_left (show l ≤ tail from inf_le_left)).congr'
  exact eventually_inf_principal.mpr (Eventually.of_forall fun i ⟨e,d⟩ => by
    simp only [Function.comp_apply,e,d])

namespace Fan.Line
variable [Fintype b.ι] {c : b.Y.A} {D : Coordinates b y c}
    (L : Fan.Line D) {a : D.W → ℂ → (H b).Mark}

lemma canonical (ha : D.Lifts a) (hy : y b.t = 0) :
    Approach b (fun i => a (L.w i) (L.u i)) L.ray.z y := by
  refine ⟨?_,L.cu.add L.d.continuous.continuousOn,?_,?_⟩
  · intro i hi
    have s := L.small i
    rw [value_pos _ hi] at s
    exact (ha _ _ s).1.tendsto.comp
      ((L.w.continuous.continuousWithinAt).prodMk_nhds (L.cu i hi))
  · have h := L.seat_cont.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
    rw [L.seat_zero hy] at h
    exact h.congr' (eventually_mem_nhdsWithin.mono fun i hi => (L.seat_lift ha i hi).symm)
  intro _
  have h := (Puiseux.continuous_q.comp L.d.continuous).continuousWithinAt
    (x := 0) (s := Ioi 0) |>.tendsto
  rw [Function.comp_apply,L.one,show Puiseux.q 0 = 1 by simp [Puiseux.q]] at h
  apply h.congr'
  filter_upwards [eventually_mem_nhdsWithin] with i hi
  have e := DFunLike.congr_fun (L.seat_lift ha i hi) b.t
  change Puiseux.q (L.d i) = Puiseux.q (L.u i + L.d i) / wet b (a (L.w i) (L.u i)) b.t
  rw [e,seat,D.time_eq _ (L.small i),value_pos _ hi,Puiseux.q_add,
    mul_comm,mul_div_cancel_right₀ _ (Puiseux.q_ne _)]

end Fan.Line
end JSP1045.Prym
#print axioms JSP1045.Prym.FaceLimit.frequent
#print axioms JSP1045.Prym.Fan.Line.canonical
