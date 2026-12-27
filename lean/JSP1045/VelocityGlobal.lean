import JSP1045.VelocityLocal
import Mathlib.Analysis.Calculus.MeanValue

/-! Integrating the logarithmic derivative along a connected variety.
The exponential image of a complex linear subspace need not be closed.
Instead one works with local logarithms and locally constant cosets. -/
noncomputable section
namespace JSP1045

open AlgebraicGeometry Set Filter Topology Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.AG

variable {G : AGp (Sp ℂ)} (d : G.SemiData)
variable {X ι : Type} [Var X] [Fintype ι] {z : X → ι → ℂ} {j : X → Points d}

/-- If all derivatives on a ball take values in a fixed subspace,
all differences of values take values in the same subspace. -/
private theorem ball_sub_mem {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {g : E → F} {a : E} {r : ℝ} (hr : 0 < r) (D : Submodule ℂ F)
    (hg : ∀ w ∈ Metric.ball a r, DifferentiableAt ℂ g w ∧
      ∀ v, fderiv ℂ g w v ∈ D) {w : E} (hw : w ∈ Metric.ball a r) :
    g w - g a ∈ D := by
  by_contra hn
  obtain ⟨l,hne,hl⟩ := Submodule.exists_le_ker_of_notMem hn
  let L := l.toContinuousLinearMap
  have hd (u) (hu : u ∈ Metric.ball a r) : HasFDerivAt (L ∘ g) (0 : E →L[ℂ] ℂ) u := by
    have e : L.comp (fderiv ℂ g u) = 0 := by
      ext v
      exact hl ((hg u hu).2 v)
    rw [← e]
    exact L.hasFDerivAt.comp u (hg u hu).1.hasFDerivAt
  have eq : l (g w) = l (g a) :=
    Metric.isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball a r).isPreconnected
      (fun u hu => (hd u hu).differentiableAt.differentiableWithinAt)
      (fun u hu => (hd u hu).fderiv) hw (Metric.mem_ball_self hr)
  exact hne (by rw [map_sub, eq, sub_self])

theorem eventually_exp_sub_of_velocity (hj : Morph j) (hz : ∀ x, EtaleCoord z x)
    (D : Submodule ℂ (LieG G)) (h : ∀ x v, velocity d j z x v ∈ D) (x : X) :
    ∀ᶠ y in 𝓝 x, ∃ v ∈ D, expG d v = j y - j x := by
  let f (y : X) := logZero d (difference d j (y,x))
  let g := f ∘ localInv z x
  obtain ⟨hf,he⟩ := local_log d hj x
  have hi := (hz x).holIsoAt
  have hf' : HolAt f x := hf
  have hg : AnalyticAt ℂ g (z x) := holAt_iff.mp
    ((show HolAt f (localInv z x (z x)) by rw [localInv_apply hi]; exact hf').comp
      (holIsoAt_localInv hi).holAt)
  have eq : f =ᶠ[𝓝 x] g ∘ z := ((localInv_left hi).fun_comp f).symm
  have hd : ∀ᶠ y in 𝓝 x, velocity d j z y = fderiv ℂ g (z y) := by
    filter_upwards [hf'.eventually, eventually_eventually_nhds.mpr he,
      eventually_chartDeriv_eq hi f eq] with y hy ey dy
    exact (velocity_log d (hz y).holIsoAt hy ey).trans dy
  have hd' : ∀ᶠ w in 𝓝 (z x), DifferentiableAt ℂ g w ∧ ∀ v, fderiv ℂ g w v ∈ D := by
    rw [← hi.map_nhds_eq]
    apply eventually_map.mpr
    filter_upwards [hd, hi.holAt.continuousAt.tendsto.eventually hg.eventually_analyticAt]
      with y hy ay
    exact ⟨ay.differentiableAt, fun v => by rw [← hy]; exact h y v⟩
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp hd'
  filter_upwards [he,eq,hi.holAt.continuousAt.tendsto.eventually (Metric.ball_mem_nhds _ hr)]
    with y ey fy wy
  have m := ball_sub_mem (g := g) hr D (fun _ hu => hb hu) wy
  change f y = g (z y) at fy
  rw [← fy, ← (show f x = g (z x) from eq.self_of_nhds)] at m
  refine ⟨_,m,?_⟩
  rw [map_sub,show expG d (f y) = _ from ey,show expG d (f x) = _ from he.self_of_nhds,
    sub_self,sub_zero]

/-- On a connected variety the image is contained in a single coset of exp(D). -/
theorem exp_sub_of_velocity [ConnectedSpace X] (hj : Morph j) (hz : ∀ x, EtaleCoord z x)
    (D : Submodule ℂ (LieG G)) (h : ∀ x v, velocity d j z x v ∈ D) (x y : X) :
    ∃ v ∈ D, expG d v = j y - j x := by
  let S := {w | ∃ v ∈ D, expG d v = j w - j x}
  have hc : IsClopen S := by
    constructor
    · apply isOpen_compl_iff.mp
      apply isOpen_iff_mem_nhds.mpr
      intro w hw
      filter_upwards [eventually_exp_sub_of_velocity d hj hz D h w] with t ht
      obtain ⟨v,hv,ev⟩ := ht
      rintro ⟨u,hu,eu⟩
      exact hw ⟨_,D.sub_mem hu hv,by rw [map_sub,eu,ev,sub_sub_sub_cancel_left]⟩
    · apply isOpen_iff_mem_nhds.mpr
      rintro w ⟨u,hu,eu⟩
      filter_upwards [eventually_exp_sub_of_velocity d hj hz D h w] with t ht
      obtain ⟨v,hv,ev⟩ := ht
      exact ⟨_,D.add_mem hv hu,by rw [map_add,ev,eu,sub_add_sub_cancel]⟩
  have hs : S.Nonempty := ⟨x,0,D.zero_mem,by rw [map_zero,sub_self]⟩
  exact show y ∈ S from hc.eq_univ hs ▸ mem_univ y

end JSP1045
