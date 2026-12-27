import OAI.AlgebraicGeometry.ZilberPink.AG.HolImage
import OAI.AlgebraicGeometry.ZilberPink.AG.SmoothAn
import OAI.AlgebraicGeometry.ZilberPink.AG.Spaces
import OAI.NumberTheory.Transcendence.Geo.An.Connectivity
import OAI.NumberTheory.Transcendence.Geo.RET.Normalize
import OAI.NumberTheory.Transcendence.Geo.Proj.AmplePowers
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

noncomputable section
namespace JSP1045.PinkBridge
open Set Topology _root_.AlgebraicGeometry
open OAI.AlgebraicGeometry.ZilberPink AG
open OAI.NumberTheory.Transcendence Analytic

/-- Normalize a connected immersive chart which is proper modulo its symmetries.
The normalized parametrization retains every continuous symmetry of the chart. -/
theorem normalize_chart {M Y : Type} [TopologicalSpace M] [Plots M] [ConnectedSpace M]
    [CManifold M] [Var Y] (f : M → Y) (sm : Smooth (model Y).π)
    (qp : IsQuasiProjective (model Y).π) (hi : ∀ m, HolImmersionAt f m)
    (hp : ∀ C : Set Y, IsCompact C → ∃ L : Set M, IsCompact L ∧ ∀ m, f m ∈ C →
      ∃ α : M → M, Continuous α ∧ f ∘ α = f ∧ α m ∈ L)
    (m₀ : M) (hd : dimZ (range f) ≤ cdim m₀) :
    ∃ (X : Type) (_ : Var X) (p : X → Y) (g : M → X),
      Smooth (model X).π ∧ IsQuasiProjective (model X).π ∧ Morph p ∧
      (∀ y, (p ⁻¹' {y}).Finite) ∧ p ∘ g = f ∧ Function.Surjective g ∧
      (∀ m, HolIsoAt g m) ∧
      (∀ α : M → M, Continuous α → f ∘ α = f → g ∘ α = g) := by
  have := NormalizeImage.assemblyStep Connectivity.assemblyStep
  have dm (m : M) : HasDim m (cdim m₀) := hasDim_iff.mpr
    (((IsLocallyConstant.iff_eventually_eq _).mpr cdim_eventually).apply_eq_of_preconnectedSpace m m₀)
  let F := points Y ∘ f
  have imm (m : M) : HolImmersionAt F m := (holIsoAt_points _).holImmersionAt.comp (hi m)
  have pc (C : Set (model Y).ratPt) (hc : IsCompact C) :
      ∃ L : Set M, IsCompact L ∧ ∀ m, F m ∈ C →
        ∃ α : M → M, Continuous α ∧ F ∘ α = F ∧ α m ∈ L := by
    obtain ⟨L,hL,h⟩ := hp _ (hc.image (pointsHomeo Y).symm.continuous)
    refine ⟨L,hL,?_⟩
    intro m hm
    obtain ⟨α,hα,e,k⟩ := h m ⟨F m,hm,(points Y).symm_apply_apply _⟩
    exact ⟨α,hα,congrArg (fun r => points Y ∘ r) e,k⟩
  have ir := zi_hol_range (fun m => (hi m).holAt)
  have support (m : M) : (F m).val.support ≤ ir.eta :=
    ir.generic.specializes (subset_closure ⟨f m,mem_range_self m,rfl⟩)
  obtain ⟨A,p,g,hint,smooth,_,fin,e,sur,iso,sym⟩ :=
    NormalizeImage.factor (X := model Y) (s := Sp.pt (.id ℂ)) dm F imm pc
      ⟨ir.eta,by rw [ir.height_eta]; exact_mod_cast hd,support⟩
  let X := AG.Space A
  let b := onPts (X := X) (Y := Y) p
  have mb : Morph b := morph_onPts _
  refine ⟨X,inferInstance,b,g,smooth,?_,mb,?_,?_,sur,iso,?_⟩
  · obtain ⟨L,h⟩ := IsQuasiProjective.exists_isAmple (model Y).π
    exact (h.pull_affine p.hom).isQuasiProjective _
  · intro y
    refine ((p.hom.finite_preimage_singleton (supp y)).preimage
      (supp_injective (X := X)).injOn).subset ?_
    intro x hx
    change b x = y at hx
    change p.hom (supp x) = supp y
    exact (hom_supp (Y := Y) p x).trans (congrArg supp hx)
  · funext m
    apply (points Y).injective
    exact (pt_points (X := X) (Y := Y) p (g m)).symm.trans (congrFun e m)
  · intro α hα eq
    exact sym α hα (congrArg (fun r => points Y ∘ r) eq)

#print axioms normalize_chart
end JSP1045.PinkBridge
