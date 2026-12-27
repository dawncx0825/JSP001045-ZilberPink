import JSP1045.PinkPolarInfinitesimal
import JSP1045.PinkJacobiRecover

/-! The projection to the reductive quotient fixes all period matrices.
Along rays in its kernel the flag representatives separate first the
abelian tangent and then the central tangent of a mixed domain. -/
noncomputable section
namespace JSP1045.PinkBridge
open OAI.AlgebraicGeometry.ZilberPink Pink Pink.PointedDomain
open OAI.NumberTheory.Transcendence Groups Matrix QGrp Hodge Analytic
open Exponential.Siegel Filter Set Topology PeriodRelations.ZetaDeterminant
open scoped OAI.NumberTheory.Transcendence.PeriodRelations.ZetaDeterminant
open scoped RealApproximation Matrix.Norms.Operator Satin Plot
attribute [local instance 100] LieRing.ofAssociativeRing

namespace DarbouxChart
variable {m n : PointedDomain} {p : Middle m} {A : PolarFamily p} {i}
    (b : DarbouxChart (A.form i))

theorem tau_eq_of_pure (q : m.Hom n) (hq : q.φ.RQ) {x y : m.dom}
    (e : q.onDom x = q.onDom y) : b.tau x = b.tau y := by
  apply congrArg b.period
  obtain ⟨r,hr⟩ := (RadLayer.mid.slab (m.D.varnish m.p)).descend p (m.D.varnish m.p) hq
  rw [← hr]
  apply Hodge.ext_fun
  intro t
  change r (q.φ (m.h x t)) = r (q.φ (m.h y t))
  rw [← q.hue,← q.hue,e]

end DarbouxChart

private lemma d_quad {r : ℕ} (τ : Mat r) {c : ℂ → Vect r} (hc : HasDerivAt c 0 0) :
    HasDerivAt (fun t => thetaQuad τ (c t)) 0 0 := by
  have h : HolAt (thetaQuad τ) (c 0) := by
    have hW : HolAt (fun v : Vect r => W τ *ᵥ v) (c 0) :=
      regAt_const.lit_mulVec regAt_id
    change HolAt (fun v : Vect r => ∑ k : Fin r, v (.inl k) * (W τ *ᵥ v) k) (c 0)
    exact RegAt.sum fun k _ => (regAt_id.apply (.inl k)).mul (hW.apply k)
  have eq := h.analyticAt.differentiableAt.hasFDerivAt.comp_hasDerivAt 0 hc
  rw [map_zero] at eq
  exact eq

namespace PolarOrigin
variable {m n : PointedDomain} (O : PolarOrigin m) {p : Middle m} {A : PolarFamily p}
    {i} (b : DarbouxChart (A.form i)) (D : ∀ i, DarbouxChart (A.form i))

theorem frame_corrected {x y : m.dom} {g} (hy : Align g (m.h x) (m.h y))
    (j k : m.P.n) :
    (depth O.θ (O.mobile x g)).val j k +
      thetaQuad ((D (some (j,k))).tau y) (O.frame (D (some (j,k))) x g) -
      thetaQuad ((D none).tau y) (O.frame (D none) x g) = O.corrected D j k y := by
  have d := (O.atPoint y).play p j k _ (O.mobile_w x g)
  change (depth O.θ (O.mobile x g)).val j k - O.center y j k -
    riff (p.scroll j k) (O.middle p y) (p.π (O.mobile x g) - O.middle p y) =
    m.P.cell j k (depth (O.T y) (O.mobile x g - O.t y)) at d
  rw [O.mobile_depth hy,map_zero,← A.difference,riff_sub] at d
  rw [O.frame_quad _ hy,O.frame_quad _ hy,corrected]
  linear_combination d

variable {q : m.Hom n} {x : m.dom} (V : ComplexChart x) {X : black x}

theorem frame_derivative (X : m.P.lie) :
    HasDerivAt (fun t : ℂ => O.frame b x (m.P.ex (t • X)))
      (b.right *ᵥ p.π ⁅X,O.T x⁆) 0 :=
  polar_linear (polar_linear (O.mobile_derivative x X) p.π) b.right.mulVecLin

lemma vertical_ray (hq : q.φ.RQ) (e : q.ray x X = 0) :
    ∀ᶠ t : ℂ in 𝓝 0, Align (m.P.ex (t • X.val)) (m.h x) (m.h (V.chart (t • X))) ∧
      b.tau (V.chart (t • X)) = b.tau x := by
  have ht := (polar_line X).continuousAt.tendsto
  rw [zero_smul] at ht
  filter_upwards [ht.eventually V.align,ht.eventually (q.fiber V)] with t h k
  exact ⟨h,b.tau_eq_of_pure q hq (k.mpr (by rw [map_smul,e,smul_zero]))⟩

theorem z_derivative (hq : q.φ.RQ) (e : q.ray x X = 0) :
    HasDerivAt (fun t : ℂ => O.z b (V.chart (t • X)))
      (b.row ((m.h x).map p.rep) *ᵥ p.π ⁅X.val,O.T x⁆) 0 := by
  rw [DarbouxChart.row,← mulVec_mulVec]
  apply (polar_linear (O.frame_derivative b X.val (x := x)) (W (b.tau x)).mulVecLin).congr_of_eventuallyEq
  filter_upwards [vertical_ray b V hq e] with t hs
  exact (O.frame_z b hs.1).symm.trans (by rw [hs.2]; rfl)

theorem corrected_derivative (hq : q.φ.RQ) (e : q.ray x X = 0)
    (v : p.π ⁅X.val,O.T x⁆ = 0) (j k) :
    HasDerivAt (fun t : ℂ => O.corrected D j k (V.chart (t • X)))
      ((depth O.θ ⁅X.val,O.T x⁆).val j k) 0 := by
  have h (s) : HasDerivAt
      (fun t : ℂ => O.frame (D s) x (m.P.ex (t • X.val))) 0 0 := by
    have f := O.frame_derivative (D s) X.val (x := x)
    rwa [v,mulVec_zero] at f
  have d := polar_linear (O.mobile_derivative x X.val) ((m.P.cell j k).comp (depth O.θ))
  have r := (d.add (d_quad ((D (some (j,k))).tau x) (h (some (j,k))))).sub
    (d_quad ((D none).tau x) (h none))
  rw [add_zero,sub_zero] at r
  apply r.congr_of_eventuallyEq
  filter_upwards [vertical_ray (D (some (j,k))) V hq e,vertical_ray (D none) V hq e]
    with t a c
  have u := O.frame_corrected D a.1 j k
  rw [a.2,c.2] at u
  exact u.symm

end PolarOrigin
#print axioms DarbouxChart.tau_eq_of_pure
#print axioms PolarOrigin.z_derivative
#print axioms PolarOrigin.corrected_derivative
end JSP1045.PinkBridge


/-! Holomorphic immersions from the pure projection, a single abelian
coordinate, and the corrected central coordinates. -/
noncomputable section
namespace JSP1045.PinkBridge
open OAI.AlgebraicGeometry.ZilberPink Pink Pink.PointedDomain
open OAI.NumberTheory.Transcendence Groups Matrix QGrp Hodge Analytic
open Exponential.Siegel Filter Set Topology PeriodRelations.ZetaDeterminant
open scoped OAI.NumberTheory.Transcendence.PeriodRelations.ZetaDeterminant
open scoped RealApproximation Matrix.Norms.Operator Satin Plot
attribute [local instance 100] LieRing.ofAssociativeRing

variable {Y : Type} [TopologicalSpace Y] [Plots Y]

private lemma stationary {E F X : Type} [TopologicalSpace X] [Plots X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [Plots E] [IsHolModel E]
    [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [Plots F] [IsHolModel F]
    [FiniteDimensional ℂ F]
    {u : E → X} {x : X} (hu : HolAt u 0) (hx : u 0 = x)
    {f : X → Y} (hf : HolAt f x)
    {v : Tg (0 : E)} (hv : dHol (f ∘ u) 0 v = 0)
    {g : X → F} (read : Reads f x g) :
    HasDerivAt (fun t : ℂ => g (u (t • tgModel 0 v))) 0 0 := by
  subst x
  obtain ⟨r,hr,e⟩ := read
  have h : HolAt (fun y => r ((f ∘ u) y)) 0 := hr.comp (f := f ∘ u) (hf.comp hu)
  have d := derHol_dHol (f := f ∘ u) hr (hf.comp hu) v
  rw [hv,map_zero,derHol_eq h] at d
  have dv := polar_line (tgModel 0 v)
  have hh : HasFDerivAt (fun y => r ((f ∘ u) y))
      (fderiv ℂ (fun y => r ((f ∘ u) y)) 0) ((0 : ℂ) • tgModel 0 v) := by
    rw [zero_smul]; exact h.analyticAt.differentiableAt.hasFDerivAt
  have hd := hh.comp_hasDerivAt 0 dv
  rw [← d] at hd
  apply hd.congr_of_eventuallyEq
  have t := dv.continuousAt.tendsto
  rw [zero_smul] at t
  exact e.symm.comp_tendsto (hu.continuousAt.tendsto.comp t)

variable {m n : PointedDomain} {p : Middle m} {A : PolarFamily p}
    {q : m.Hom n} {f : m.dom → Y} {x : m.dom}

theorem DarbouxChart.reads_tau {i} (b : DarbouxChart (A.form i))
    (hq : q.φ.RQ) (r : Reads f x q.onDom) : Reads f x b.tau := by
  obtain ⟨s,hs,h,j⟩ := q.local_section hq.1 x
  obtain ⟨u,hu,e⟩ := r.comp (((hs.symm ▸ b.hol_tau x : HolAt b.tau (s (q.onDom x)))).comp h)
  refine ⟨u,hu,e.trans ?_⟩
  filter_upwards [(q.cont.tendsto x).eventually j] with y hy
  exact b.tau_eq_of_pure q hq hy

private lemma three_tests {E F G X I : Type} [TopologicalSpace X] [Plots X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [Plots E] [IsHolModel E]
    [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [Plots F] [IsHolModel F]
    [FiniteDimensional ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G] [Plots G] [IsHolModel G]
    [FiniteDimensional ℂ G]
    {u : E → X} {x : X} (hu : HolIsoAt u 0) (hx : u 0 = x)
    {f : X → Y} (hf : HolAt f x)
    {a : X → F} {b : X → G} {c : I → I → X → ℂ}
    (ha : Reads f x a) (hb : Reads f x b) (hc : ∀ i j, Reads f x (c i j))
    (detect : ∀ v : E, HasDerivAt (fun t : ℂ => a (u (t • v))) 0 0 →
      HasDerivAt (fun t : ℂ => b (u (t • v))) 0 0 →
      (∀ i j, HasDerivAt (fun t : ℂ => c i j (u (t • v))) 0 0) → v = 0) :
    HolImmersionAt f x := by
  subst x
  apply hu.holImmersionAt_comp_iff.mp
  apply HolImmersionAt.of_injective_dHol_of_hasDim (pureDim_model E 0) (hf.comp hu.holAt)
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  apply (tgModel 0).injective
  rw [map_zero]
  exact detect _ (stationary hu.holAt rfl hf hv ha) (stationary hu.holAt rfl hf hv hb)
    (fun i j => stationary hu.holAt rfl hf hv (hc i j))

private lemma pure_ray (V : ComplexChart x) (w : ComplexChart (q.onDom x))
    {X : black x} (h : HasDerivAt (fun t : ℂ => (w.chart.symm ∘ q.onDom) (V.chart (t • X))) 0 0) :
    q.ray x X = 0 := by
  have d := polar_line X
  apply (polar_linear d (q.ray x)).unique
  apply h.congr_of_eventuallyEq
  have t := d.continuousAt.tendsto
  rw [zero_smul] at t
  filter_upwards [t.eventually (q.on_chart V w),
    ((q.tendsto_ray x).comp t).eventually (w.chart.open_source.eventually_mem w.valid)]
      with z hz ez
  rw [Function.comp_apply,hz]
  exact (w.chart.left_inv ez).symm

namespace PolarOrigin

set_option maxHeartbeats 1150000 in
theorem immersion_of_reads (O : PolarOrigin m) (D : ∀ i, DarbouxChart (A.form i))
    (hq : q.φ.RQ) (hf : HolAt f x) (pure : Reads f x q.onDom)
    (z : Reads f x (O.z (D none))) (c : ∀ j k, Reads f x (O.corrected D j k)) :
    HolImmersionAt f x := by
  letI modX : IsHolModel (black x) := Satin.model_sub _
  obtain ⟨V⟩ := face_exists x
  obtain ⟨w⟩ := face_exists (q.onDom x)
  letI modY : IsHolModel (black (q.onDom x)) := Satin.model_sub _
  refine @three_tests Y _ _ (black x) (black (q.onDom x)) (Fin (D none).g → ℂ) m.dom m.P.n _ _ _ _ _ _ modX _ _ _ _ _ modY _ _ _ _ _ _ _
    V.chart x (V.chart.holIsoAt V.valid) V.center f hf (w.chart.symm ∘ q.onDom) (O.z (D none)) (O.corrected D)
    (pure.comp w.symm_hol) z c ?_
  intro X ht hz hc
  have e := pure_ray V w ht
  have d := (O.z_derivative (D none) V hq e).unique hz
  have a := O.vertical_middle (D none) hq e d
  apply O.vertical_zero hq e a
  exact Matrix.ext fun j k => (O.corrected_derivative D V hq e a j k).unique (hc j k)

end PolarOrigin
#print axioms DarbouxChart.reads_tau
#print axioms PolarOrigin.immersion_of_reads
end JSP1045.PinkBridge
