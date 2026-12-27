import JSP1045.ExpBound
import OAI.AlgebraicGeometry.ZilberPink.AG.EtaleDeriv
import OAI.AlgebraicGeometry.ZilberPink.AG.EtaleExist
import OAI.AlgebraicGeometry.ZilberPink.AG.LocalOps

/-! The logarithmic differential in an algebraic coordinate system. -/
noncomputable section
namespace JSP1045
open AlgebraicGeometry Set Filter Topology Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.AG
attribute [local instance] expTheory
variable {G : AGp (Sp ℂ)} (d : G.SemiData)

theorem exp_iso (u : LieG G) : HolIsoAt (expG d) u := by
  obtain ⟨e,he,eq⟩ := AGp.exp_chart (G := G) (s := Sp.pt (.id ℂ)) u
  exact (e.holIsoAt he).congr (.of_forall fun z => congrFun eq z)

def logZero : Points d → LieG G := localInv (expG d) 0

theorem logZero_hol : HolAt (logZero d) 0 := by
  have h := (holIsoAt_localInv (exp_iso d 0)).holAt
  rwa [map_zero] at h

theorem logZero_exp : ∀ᶠ v in 𝓝 (0 : LieG G), logZero d (expG d v) = v :=
  localInv_left (exp_iso d 0)

variable {X ι : Type} [Var X] [Fintype ι] {z : X → ι → ℂ} {x : X}

theorem linear_morphAt (l : (ι → ℂ) →ₗ[ℂ] ℂ) (hz : MorphAt z x) :
    MorphAt (fun y => l (z y)) x := by
  classical
  have e (y : X) : l (z y) = ∑ i, z y i * l (Pi.single i 1) := by
    have e' : z y = ∑ i, z y i • (Pi.single i (1 : ℂ) : ι → ℂ) := by
      ext j
      simp [Finset.sum_apply,Pi.single_apply]
    conv_lhs => rw [e']
    simp [map_sum]
  simp_rw [e]
  exact MorphAt.finset_sum _ (fun i _ => (hz.apply i).mul (MorphAt.const _))

/-- Every linear combination of logarithmic differentials at the identity
is the differential of a regular germ there. -/
theorem regular_jet (l : LieG G →ₗ[ℂ] ℂ) :
    ∃ f : Points d → ℂ, MorphAt f 0 ∧ ∀ {X ι : Type} [Var X] [Fintype ι]
      {x : X} {z : X → ι → ℂ} (g : X → Points d), HolIsoAt z x → HolAt g x → g x = 0 →
        ∀ v, chartDeriv z (f ∘ g) x v = l (chartDeriv z (logZero d ∘ g) x v) := by
  have sm : Smooth (model (Points d)).π := (good d).smooth
  obtain ⟨m,a,ha⟩ := (smoothPt (0 : Points d)).exists_etaleCoord
  let b := logZero d ∘ localInv a (0 : Points d)
  have hb : AnalyticAt ℂ b (a 0) := holAt_iff.mp
    ((show HolAt (logZero d) (localInv a 0 (a 0)) by
      rw [localInv_apply ha.holIsoAt]; exact logZero_hol d).comp
        (holIsoAt_localInv ha.holIsoAt).holAt)
  let L := l.toContinuousLinearMap.comp (fderiv ℂ b (a 0))
  refine ⟨L ∘ a,linear_morphAt L.toLinearMap ha.morphAt,?_⟩
  intro Y J _ _ y u g hu hg h0 v
  let F := (a ∘ g) ∘ localInv u y
  have mF : F (u y) = a 0 := by simp [F,localInv_apply hu,h0]
  have hj : HolAt a (g y) := h0.symm ▸ ha.holIsoAt.holAt
  have hf : HasFDerivAt F (chartDeriv u (a ∘ g) y) (u y) :=
    hasFDerivAt_chartDeriv hu (hj.comp hg)
  have hb' : HasFDerivAt b (fderiv ℂ b (a 0)) (F (u y)) := by
    rw [mF]; exact hb.differentiableAt.hasFDerivAt
  have he : b ∘ F =ᶠ[𝓝 (u y)] (logZero d ∘ g) ∘ localInv u y := by
    have ht := hg.continuousAt.tendsto.comp (tendsto_localInv hu)
    rw [h0] at ht
    exact (ht.eventually (localInv_left ha.holIsoAt)).mono (fun w hw => congrArg (logZero d) hw)
  have hd := ((hb'.comp (u y) hf).congr_of_eventuallyEq he.symm).fderiv
  change fderiv ℂ (L ∘ F) (u y) v = l (fderiv ℂ ((logZero d ∘ g) ∘ localInv u y) (u y) v)
  rw [(L.hasFDerivAt.comp (u y) hf).fderiv,hd]
  rfl

def difference (j : X → Points d) (p : X × X) : Points d := j p.1 + -(j p.2)

theorem difference_morph {j : X → Points d} (hj : Morph j) : Morph (difference d j) :=
  (add_morph d).comp ((hj.comp morph_fst).prodMk ((neg_morph d).comp (hj.comp morph_snd)))

def velocity (j : X → Points d) (z : X → ι → ℂ) (x : X) : (ι → ℂ) →L[ℂ] LieG G :=
  chartDeriv z (fun y => logZero d (difference d j (y,x))) x

end JSP1045
