import JSP1045.PinkPolarFactor
import JSP1045.PinkJacobiTravel
import JSP1045.PinkThetaSlow

/-! Polynomial growth for all theta coordinates on horizontal half-planes. -/
noncomputable section
namespace JSP1045.PinkBridge.PolarOrigin
open OAI.AlgebraicGeometry.ZilberPink Pink Pink.PointedDomain
open OAI.NumberTheory.Transcendence Groups Matrix QGrp Hodge Analytic
open Exponential.Siegel ThetaSpace Filter Set Topology
open scoped Plot Matrix.Norms.Elementwise MixedTate.Jets
open JSP1045.Jacobi JSP1045.PinkGrowth

variable {m : PointedDomain} (O : PolarOrigin m) {p : Middle m} {A : PolarFamily p}
    (D : ∀ i, DarbouxChart (A.form i)) [BasisBounds.{0}] (G : Grid (D none).g)
    {a : ℂ → m.dom} {x : m.dom}

lemma period_ray (i) (h : ∀ z : ℂ, -1 < z.re → HolAt a z) :
    SiegelRay ((D i).tau ∘ a) := by
  refine ⟨fun z _ => (D i).siegel (A.pos i _),fun z hz k l => ?_⟩
  have b := ((D i).hol_tau (a z)).comp (h z hz)
  exact ((PeriodRelations.ZetaDeterminant.regAt_matrix.mp b k l).analyticAt).differentiableAt

lemma null_slow (i) (u : TChar (D none).g) (h : ∀ z : ℂ, -1 < z.re → HolAt a z) :
    Slow (fun z => thetaF u.vec ((D i).tau (a z)) 0) := by
  refine (period_ray D i h).slow u ⟨0,by ext; simp⟩ (fun z hz => ?_)
  exact ((hol_null_raw D i u _).comp (h z (by linarith))).analyticAt.differentiableAt

lemma middle_slow (i) (u : G.I) (e : ∀ z, O.T (a z) = O.T x)
    (h : ∀ z : ℂ, -1 < z.re → HolAt a z) :
    Slow (fun z => O.middleRaw D G i (a z) u) := by
  have eq : (fun z => O.middleRaw D G i (a z) u) =
      fun z => thetaF u.val.vec ((D i).tau (a z)) (O.w (D i) x) := by
    funext z
    rw [middleRaw,O.w_fixed (D i) (e z)]
  rw [eq]
  apply (period_ray D i h).slow u.val (O.w_real (D i) x)
  intro z hz
  simp only [Function.comp_apply]
  rw [← eq]
  exact ((O.hol_middleRaw D G i e (h z (by linarith))).apply u).analyticAt.differentiableAt

theorem middle_travel (i) (e : ∀ z, O.T (a z) = O.T x)
    (h : ∀ z : ℂ, -1 < z.re → HolAt a z) :
    Travel (O.middleRaw D G i) (weight D i) a (4^(D none).g) :=
  ⟨by positivity,shade _,shade_one _,fun j => (shade_slow _).mul (O.middle_slow D G i j e h),
    fun t => shade_scale (period_ray D i h) (z := t * Complex.I) (by simp)⟩

lemma center_slow (l : PairIndex m) (j : Bool × G.I × G.I)
    (e : ∀ z, O.T (a z) = O.T x) (h : ∀ z : ℂ, -1 < z.re → HolAt a z) :
    Slow (fun z => O.centerRaw D G l (a z) j) := by
  rcases j with ⟨(_|_),u,v⟩
  · exact (O.middle_slow D G none u e h).mul (null_slow D (some l) v.val h)
  · have b : Slow (fun z => expi (O.center (a z) l.1 l.2)) := by
      simp only [fun z => O.center_fixed (e z)]
      exact Slow.const _
    exact (b.mul (O.middle_slow D G (some l) v e h)).mul (null_slow D none u.val h)

theorem center_travel (l : PairIndex m) (e : ∀ z, O.T (a z) = O.T x)
    (h : ∀ z : ℂ, -1 < z.re → HolAt a z) :
    Travel (O.centerRaw D G l) (weight D none * weight D (some l)) a ((4^(D none).g)^2) := by
  refine ⟨by positivity,fun z => shade (D none).g z ^ 2,by simp [shade_one],
    fun j => ((shade_slow _).pow 2).mul (O.center_slow D G l j e h),fun t => ?_⟩
  let z := (t : ℂ) * Complex.I
  have l₁ := shade_scale (period_ray D none h) (z := z) (by simp [z])
  have l₂ := shade_scale (period_ray D (some l) h) (z := z) (by simp [z])
  have r := mul_le_mul l₁ l₂ (mul_nonneg (norm_nonneg _) (weight_pos D (some l) (a 1)).le)
    (mul_nonneg (by positivity) (weight_pos D none (a z)).le)
  rw [mul_mul_mul_comm,mul_mul_mul_comm (4^_),← sq,← sq] at r
  rw [norm_pow]
  exact r

end JSP1045.PinkBridge.PolarOrigin
#print axioms JSP1045.PinkBridge.PolarOrigin.middle_travel
#print axioms JSP1045.PinkBridge.PolarOrigin.center_travel
