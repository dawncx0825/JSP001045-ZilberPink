import JSP1045.PinkPureDetect
import OAI.NumberTheory.Transcendence.Geo.An.Immersion

/-! The prime tests jointly give a split holomorphic immersion whenever
their differentials detect all negative directions. -/

noncomputable section
namespace JSP1045.PinkBridge
open OAI.AlgebraicGeometry.ZilberPink Pink PointedDomain Hodge
open OAI.NumberTheory.Transcendence Groups Matrix Set Filter Topology Analytic
open scoped OAI.NumberTheory.Transcendence.PeriodRelations.ZetaDeterminant
open scoped RealApproximation Matrix.Norms.Operator Satin Plot
attribute [local instance 100] LieRing.ofAssociativeRing

variable {m : PointedDomain} {I : Type} [Fintype I] {a : I → PrimeArrow m}

private lemma hol_combine {X : Type} [TopologicalSpace X] [Plots X] {x : X}
    {V : I → Type} [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    [∀ i, NormedSpace ℂ (V i)] [∀ i, FiniteDimensional ℂ (V i)]
    [∀ i, Plots (V i)] [∀ i, IsHolModel (V i)]
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace ℂ Y]
    [Plots Y] [IsHolModel Y]
    (l : (∀ i, V i) →ₗ[ℂ] Y) {B : X → ∀ i, V i} (h : HolAt B x) :
    HolAt (l ∘ B) x := (regAt_clm l.toContinuousLinearMap).comp h

theorem SeparatesRays.immersion (ha : SeparatesRays a) (x : m.dom) :
    HolImmersionAt (fun y i => (a i).f.onDom y) x := by
  let α := LinearMap.pi (fun i => (a i).f.ray x)
  have inj : Function.Injective α := (injective_iff_map_eq_zero α).mpr
    fun X h => ha.detect x X (fun i => congrFun h i)
  obtain ⟨l,hl⟩ := α.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  obtain ⟨v⟩ := face_exists x
  let w (i : I) := Classical.choice (face_exists ((a i).f.onDom x))
  let B := fun y : ∀ i, (a i).target.dom => fun i => (w i).chart.symm (y i)
  let b : ∀ i, (a i).target.dom := fun i => (a i).f.onDom x
  have hb : HolAt B b := regAt_pi.mpr fun i =>
    (w i).symm_hol.comp (f := fun y : ∀ i, (a i).target.dom => y i) (regAt_apply i)
  have : ∀ i, IsHolModel (black ((a i).f.onDom x)) := fun i => Satin.model_sub _
  have h : HolAt (l ∘ B) b := hol_combine (V := fun i => black ((a i).f.onDom x)) l hb
  have z : B b = 0 := funext fun i => (w i).symm_center
  have j : HolAt v.chart ((l ∘ B) b) := by rw [Function.comp_apply,z,map_zero]; exact v.hol
  refine ⟨regAt_pi.mpr (fun i => (a i).f.hol x), v.chart ∘ l ∘ B,j.comp h,?_⟩
  have e : ∀ᶠ p in 𝓝 (0 : black x), ∀ i,
      (w i).chart.symm ((a i).f.onDom (v.chart p)) = (a i).f.ray x p := by
    apply eventually_all.mpr
    intro i
    filter_upwards [(a i).f.on_chart v (w i),
      ((a i).f.tendsto_ray x).eventually ((w i).chart.eventually_left_inv (w i).valid)]
      with p h₁ h₂
    rwa [h₁]
  filter_upwards [v.right,v.symm_tendsto.eventually e] with y hy he
  have u : B (fun i => (a i).f.onDom y) = α (v.chart.symm y) := by
    rw [hy] at he
    exact funext he
  have t : l (α (v.chart.symm y)) = v.chart.symm y := DFunLike.congr_fun hl _
  exact (congrArg v.chart ((congrArg l u).trans t)).trans hy

theorem product_immersion {X Y : I → Type} [∀ i, TopologicalSpace (X i)]
    [∀ i, Plots (X i)] [∀ i, TopologicalSpace (Y i)] [∀ i, Plots (Y i)]
    (f : ∀ i, X i → Y i) (x : ∀ i, X i) (h : ∀ i, HolImmersionAt (f i) (x i)) :
    HolImmersionAt (fun y : ∀ i, X i => fun i => f i (y i)) x := by
  choose r hr he using fun i => (h i).exists_retract
  refine ⟨regAt_pi.mpr (fun i =>
    (h i).holAt.comp (f := fun y : ∀ i, X i => y i) (regAt_apply i)),
    fun y i => r i (y i),regAt_pi.mpr (fun i =>
    (hr i).comp (f := fun y : ∀ i, Y i => y i) (regAt_apply i)),?_⟩
  have e : ∀ᶠ y in 𝓝 x, ∀ i, r i (f i (y i)) = y i :=
    eventually_all.mpr fun i => (continuous_apply i).continuousAt.eventually (he i)
  exact e.mono fun _ h => funext h

theorem SeparatesRays.compose (ha : SeparatesRays a) (x : m.dom)
    {Y : I → Type} [∀ i, TopologicalSpace (Y i)] [∀ i, Plots (Y i)]
    (f : ∀ i, (a i).target.dom → Y i)
    (hf : ∀ i, HolImmersionAt (f i) ((a i).f.onDom x)) :
    HolImmersionAt (fun y i => f i ((a i).f.onDom y)) x :=
  (product_immersion (X := fun i => (a i).target.dom) f (fun i => (a i).f.onDom x) hf).comp
    (f := fun y i => (a i).f.onDom y) (ha.immersion x)

end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.SeparatesRays.compose
