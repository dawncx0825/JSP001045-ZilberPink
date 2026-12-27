import JSP1045.VelocityLocal
import JSP1045.GaussRank
import JSP1045.Diagonal
import JSP1045.ConstantImage

/-! The Gauss map of the logarithmic differential is algebraic. For a
constant rank projection of the logarithm its image plane is constant
along the analytic fibers. -/
noncomputable section
namespace JSP1045
open AlgebraicGeometry Set Filter Topology Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.AG

variable {G : AGp (Sp ℂ)} (d : G.SemiData)
variable {X ι : Type} [Var X] [Fintype ι] {z : X → ι → ℂ} {x : X} {j : X → Points d}

theorem velocity_morphAt (sm : Smooth (model X).π) (hj : Morph j) (hz : EtaleCoord z x)
    (v : ι → ℂ) (l : LieG G →ₗ[ℂ] ℂ) :
    MorphAt (fun y => l (velocity d j z y v)) x := by
  obtain ⟨f,hf,h⟩ := regular_jet d l
  have e (u : X) : difference d j (u,u) = 0 := add_neg_cancel _
  have reg : MorphAt f (difference d j (x,x)) := by rw [e]; exact hf
  have a := morphAt_diagonal_chartDeriv sm hz
    (reg.comp_morph (difference_morph d hj)) v
  apply a.congr
  filter_upwards [hz.eventually] with y hy
  exact h (fun u => difference d j (u,y)) hy.holIsoAt
    (((difference_morph d hj).comp (Morph.id.prodMk (Morph.const y))).holAt y) (e y) v

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
variable (P : LieG G →ₗ[ℂ] F)

def plane (j : X → Points d) (z : X → ι → ℂ) (x : X) : (ι → ℂ) →ₗ[ℂ] F :=
  P.comp (velocity d j z x).toLinearMap

omit [FiniteDimensional ℂ F] in
theorem plane_regular (sm : Smooth (model X).π) (hj : Morph j) (hz : ∀ x, EtaleCoord z x) :
    ∀ x v (l : F →ₗ[ℂ] ℂ), MorphAt (fun y => l (plane d P j z y v)) x :=
  fun x v l => velocity_morphAt d sm hj (hz x) v (l.comp P)

omit [FiniteDimensional ℂ F] in
theorem plane_local {f : X → LieG G} {b : Points d} (hz : HolIsoAt z x)
    (hf : HolAt f x) (he : ∀ᶠ y in 𝓝 x, expG d (f y) = j y - b) :
    ∃ g : (ι → ℂ) → F, AnalyticAt ℂ g (z x) ∧
      ∀ᶠ y in 𝓝 x, g (z y) = P (f y) ∧
        (fderiv ℂ g (z y)).toLinearMap = plane d P j z y := by
  let u := f ∘ localInv z x
  have h : AnalyticAt ℂ u (z x) :=
    holAt_iff.mp ((show HolAt f (localInv z x (z x)) by rw [localInv_apply hz]; exact hf).comp
      (holIsoAt_localInv hz).holAt)
  let p := P.toContinuousLinearMap
  refine ⟨p ∘ u,(p.analyticAt _).comp h,?_⟩
  have hu : f =ᶠ[𝓝 x] u ∘ z := ((localInv_left hz).fun_comp f).symm
  filter_upwards [hu,hz.eventually,hf.eventually,eventually_eventually_nhds.mpr he,
    eventually_chartDeriv_eq hz f hu,hz.holAt.continuousAt.tendsto.eventually h.eventually_analyticAt]
    with y hy hzy hfy hey hd ha
  refine ⟨congrArg P hy.symm,?_⟩
  unfold plane
  rw [velocity_log d hzy hfy hey, hd, (p.hasFDerivAt.comp _ ha.differentiableAt.hasFDerivAt).fderiv]
  rfl

theorem plane_constant {f : X → LieG G} {b : Points d} (hz : HolIsoAt z x)
    (hf : HolAt f x) (he : ∀ᶠ y in 𝓝 x, expG d (f y) = j y - b)
    (hr : ∀ᶠ y in 𝓝 x, finrank ℂ (plane d P j z y).range = finrank ℂ (plane d P j z x).range) :
    ∀ᶠ y in 𝓝 x, P (f y) = P (f x) → (plane d P j z y).range = (plane d P j z x).range := by
  obtain ⟨g,hg,h⟩ := plane_local d P hz hf he
  have eq (y) (hy : (fderiv ℂ g (z y)).toLinearMap = plane d P j z y) :
      (fderiv ℂ g (z y)).range = (plane d P j z y).range := congrArg LinearMap.range hy
  have h0 := eq x h.self_of_nhds.2
  have rc : ∀ᶠ t in 𝓝 (z x), finrank ℂ (fderiv ℂ g t).range = finrank ℂ (fderiv ℂ g (z x)).range := by
    rw [← hz.map_nhds_eq]
    exact eventually_map.mpr ((h.and hr).mono fun y hy => by rw [eq y hy.1.2,h0,hy.2])
  filter_upwards [h,hz.holAt.continuousAt.tendsto.eventually (constant_image hg rc)] with y hy hc
  intro e
  rw [← eq y hy.2, ← h0]
  exact hc (by rw [hy.1, h.self_of_nhds.1,e])

end JSP1045
