import JSP1045.IntegralGrowth
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Direct estimates for semialgebraic families of the relative path
integrals appearing in Betti.relValue_of_integral. The endpoint correction
is kept separate from the integrand. -/
noncomputable section
namespace JSP1045.PanelGrowth
open _root_.Topology Filter Set Matrix MeasureTheory
open scoped unitInterval
open OAI.NumberTheory.Transcendence Geo
open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink.Coefficients
open OAI.AlgebraicGeometry.ZilberPink.PurePeriod
open OAI.AlgebraicGeometry.ZilberPink.Jacobi.GrowthData

structure PathFamily (H : Hall) (A : Type) [SACoord A] [TopologicalSpace A] (m : ℕ) where
  ok : H.Pt × A → Prop
  sa : SA univ ok
  opens : IsOpen {z | ok z}
  covers (x : H.Pt) : ∃ a, ok (x,a)
  integrand : Fin m → (H.Pt × A) × ℝ → ℂ
  correction : Fin m → H.Pt × A → ℂ
  sa_integrand (i) : SA univ (integrand i)
  sa_correction (i) : SA univ (correction i)
  cont_integrand (i z) : ok z → ∀ t : I, ContinuousAt (integrand i) (z,t)
  cont_correction (i z) : ok z → ContinuousAt (correction i) z

namespace PathFamily
variable {H : Hall} {A : Type} [SACoord A] [TopologicalSpace A] {m : ℕ}
  (p : PathFamily H A m)

def majorant (z : (H.Pt × A) × I) :=
  ∑ i, (‖p.integrand i (z.1,z.2)‖ + ‖p.correction i z.1‖)

private lemma continuousSum {T : Type} [TopologicalSpace T] {t : T} {ι : Type} (s : Finset ι)
    {f : ι → T → ℝ} (h : ∀ i, ContinuousAt (f i) t) : ContinuousAt (fun x => ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact continuousAt_const
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

def paths : Paths H.Pt A where
  ok := p.ok
  sa := p.sa
  size := p.majorant
  sa_size := by
    apply SA.sum
    intro i _
    exact ((p.sa_integrand i).comp (SA.self.fst.prod_mk SA.self.snd.val)).norm.add
      ((p.sa_correction i).comp SA.self.fst).norm
  local_choice x := by
    obtain ⟨a,ha⟩ := p.covers x
    refine ⟨a,(continuous_id.prodMk (continuous_const (y := a))).continuousAt
      (p.opens.mem_nhds ha),fun t => ?_⟩
    refine continuousSum Finset.univ (f := fun i (w : H.Pt × I) =>
      ‖p.integrand i ((w.1,a),w.2)‖ + ‖p.correction i (w.1,a)‖) ?_
    intro i
    have c : Continuous (fun w : H.Pt × I => (w.1,a)) := by fun_prop
    exact (((p.cont_integrand i _ ha t).comp (f := fun w : H.Pt × I => ((w.1,a),(w.2:ℝ)))
      (c.prodMk continuous_snd.subtype_val).continuousAt).norm.add
      ((p.cont_correction i _ ha).comp (f := fun w : H.Pt × I => (w.1,a)) c.continuousAt).norm)

def period (i : Fin m) (z : H.Pt × A) :=
  (∫ t in (0:ℝ)..1, p.integrand i (z,t)) + p.correction i z

theorem estimate (i : Fin m) (z : H.Pt × A) {K : ℝ}
    (h : ∀ t, p.majorant (z,t) < K) : ‖p.period i z‖ ≤ K := by
  have hs (t : I) : ‖p.integrand i (z,t)‖ + ‖p.correction i z‖ ≤ K :=
    (Finset.single_le_sum (f := fun j => ‖p.integrand j (z,t)‖ + ‖p.correction j z‖)
      (fun _ _ => by positivity) (Finset.mem_univ i)).trans (h t).le
  have u : ‖∫ t in (0:ℝ)..1, p.integrand i (z,t)‖ ≤ (K - ‖p.correction i z‖) * |(1:ℝ)-0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    rw [uIoc_of_le zero_le_one]
    intro t ht
    exact le_sub_iff_add_le.mpr (hs ⟨t,ht.1.le,ht.2⟩)
  rw [sub_zero,abs_one,mul_one] at u
  exact (norm_add_le _ _).trans (le_sub_iff_add_le.mp u)

structure Reads (f : H.Mark → ℂ) where
  w : Fin m → H.Mark × A → ℂ
  flat (i) : IsLocallyConstant (fun z : markedSet p.paths => w i z.val)
  eval (s a) : p.ok (H.loc s,a) →
    f s = ∑ i, w i (s,a) * p.period i (H.loc s,a)

variable [SASpace univ A] {S : Type} [SACoord S] [TopologicalSpace S] [SASpace univ S]
    {f : H.Mark → ℂ} {p}

theorem Reads.bound (h : p.Reads f) {x : S → H.Mark} (cx : Continuous x)
    (sa : SemialgebraicMark x) {b : Growth S} (hb : b.marks x) : b.Bound (f ∘ x) := by
  obtain ⟨a,K,hK,hk⟩ := p.paths.chooseBound sa hb
  have hv (i : Fin m) : b.Bound (fun y => p.period i (H.loc (x y),a y)) :=
    Growth.bound_iff_soft.mpr (hK.soft.of_le (.of_forall fun y => p.estimate i _ (hk y).2))
  have hw (i : Fin m) := coefficient_bound (h.flat i) cx sa (a := a) (fun y => (hk y).1) b
  exact (Growth.sum (s := Finset.univ) (fun i _ => (hw i).mul (hv i))).congr
    (fun y => (h.eval (x y) (a y) (hk y).1).symm)

end PathFamily

variable {H : Hall} {n : Type} [Fintype n] [DecidableEq n] {P : H.Mark → GL n ℂ}

theorem upper_periods (h : ∀ i j, ∃ (A : Type) (_ : SACoord A) (_ : TopologicalSpace A)
    (_ : SASpace univ A) (m : ℕ) (p : PathFamily H A m),
    Nonempty (p.Reads (fun s => (P s).val i j))) : Upper P := by
  intro S _ _ _ x cx sa b hb i j
  obtain ⟨A,a,t,u,m,p,⟨q⟩⟩ := h i j
  exact q.bound cx sa hb

end JSP1045.PanelGrowth
#print axioms JSP1045.PanelGrowth.upper_periods
