import OAI.AlgebraicGeometry.ZilberPink.AG.EtaleDeriv
import OAI.AlgebraicGeometry.ZilberPink.AG.LocalOps
import OAI.AlgebraicGeometry.ZilberPink.AG.SmoothAn
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! Regularity of the first partial derivative restricted to the diagonal. -/
noncomputable section
namespace JSP1045
open AlgebraicGeometry Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.AG
variable {X ι : Type} [Var X] [Fintype ι] {z : X → ι → ℂ} {x : X} {f : X × X → ℂ}

/-- Use the two disjoint copies of the coordinate set to chart the product. -/
theorem etaleCoord_pair (sm : Smooth (model X).π) (hz : EtaleCoord z x) :
    EtaleCoord (fun p : X × X => Sum.elim (z p.1) (z p.2)) (x,x) := by
  have : Smooth (model (X × X)).π := smooth_prod sm sm
  refine ⟨smoothPt _, MorphAt.pi ?_, ?_⟩
  · rintro (i|i)
    · exact (hz.morphAt.apply i).comp (x := (x,x)) (morph_fst.morphAt (x,x))
    · exact (hz.morphAt.apply i).comp (x := (x,x)) (morph_snd.morphAt (x,x))
  · let join (p : (ι → ℂ) × (ι → ℂ)) := Sum.elim p.1 p.2
    refine HolIsoAt.comp (g := join) ?_ (hz.holIsoAt.prodMap hz.holIsoAt)
    refine ⟨regAt_pi.mpr ?_, fun w => (w ∘ Sum.inl, w ∘ Sum.inr),
      (RegAt.pi fun _ => regAt_apply _).prodMk (RegAt.pi fun _ => regAt_apply _),
      .rfl,.of_forall fun w => funext ?_⟩
    · rintro (i|i)
      · exact regAt_fst.apply i
      · exact regAt_snd.apply i
    · rintro (_ | _) <;> rfl

theorem chartDeriv_pair_left (sm : Smooth (model X).π) (hz : EtaleCoord z x)
    (hf : MorphAt f (x,x)) (v : ι → ℂ) :
    chartDeriv (fun p : X × X => Sum.elim (z p.1) (z p.2)) f (x,x) (Sum.elim v 0) =
      chartDeriv z (fun u => f (u,x)) x v := by
  let Z (p : X × X) := Sum.elim (z p.1) (z p.2)
  let j (u : ι → ℂ) := Sum.elim u (z x)
  let J : (ι → ℂ) →L[ℂ] (ι ⊕ ι → ℂ) :=
    ContinuousLinearMap.pi (Sum.elim (fun i => ContinuousLinearMap.proj i) (fun _ => 0))
  have hj : HasFDerivAt j J (z x) := by
    apply hasFDerivAt_pi'.mpr
    rintro (i|i)
    · exact hasFDerivAt_apply i (z x)
    · exact hasFDerivAt_const (z x i) (z x)
  have hv : J v = Sum.elim v 0 := by funext i; cases i <;> rfl
  have hZ : HolIsoAt Z (x,x) := (etaleCoord_pair sm hz).holIsoAt
  let g := f ∘ localInv Z (x,x)
  have hg : HasFDerivAt g (chartDeriv Z f (x,x)) (j (z x)) :=
    hasFDerivAt_chartDeriv hZ hf.holAt
  have ht : Tendsto (fun u : X => (u,x)) (𝓝 x) (𝓝 (x,x)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have he : (fun u => f (u,x)) =ᶠ[𝓝 x] (g ∘ j) ∘ z := by
    filter_upwards [ht.eventually (localInv_left hZ)] with y hy
    exact congrArg f hy.symm
  rw [chartDeriv_eq hz.holIsoAt _ he, (hg.comp (z x) hj).fderiv, ← hv]
  rfl

/-- A function regular near a diagonal point has regular first partial
derivatives along the diagonal, taken in any fixed étale coordinates. -/
theorem morphAt_diagonal_chartDeriv (sm : Smooth (model X).π) (hz : EtaleCoord z x)
    (hf : MorphAt f (x,x)) (v : ι → ℂ) :
    MorphAt (fun y => chartDeriv z (fun u => f (u,y)) y v) x := by
  have hd : MorphAt (fun y : X => (y,y)) x := MorphAt.id.prodMk MorphAt.id
  have h := (etaleCoord_pair sm hz).morphAt_chartDeriv hf (MorphAt.const (Sum.elim v 0))
  apply (h.comp (f := fun y : X => (y,y)) hd).congr
  filter_upwards [hz.eventually,hd.tendsto.eventually hf.eventually] with y hy hfy
  exact chartDeriv_pair_left sm hy hfy v

#print axioms morphAt_diagonal_chartDeriv
end JSP1045
