import JSP1045.AbelianImage
import JSP1045.LieSaturation
import JSP1045.TorusProject
import OAI.NumberTheory.Transcendence.MixedTate.AV.Construct

/-! Projected periods of an algebraic subgroup span its abelian Lie image. -/
noncomputable section
namespace JSP1045
open AlgebraicGeometry Set OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.AG
attribute [local instance] expTheory
variable {G : AGp (Sp ℂ)} (d : G.SemiData) (H : AddSubgroup (Points d))

/-- The projected periods may miss some periods in the image, since the
kernel on the subgroup may be disconnected. Each missing period has a
positive multiple which lifts, so their real spans coincide. -/
theorem abelian_span (hc : ZC (H : Set (Points d))) (L : Submodule ℂ (LieG G))
    (hh : ∀ x ∈ H, ∃ v ∈ L, expG d v = x) (he : ∀ v ∈ L, expG d v ∈ H) :
    let q := Sp.pt (.id ℂ)
    Submodule.span ℝ ((d.p.d q) '' {v | v ∈ L ∧ v ∈ G.lattice q}) =
      (L.map (d.p.d q)).restrictScalars ℝ := by
  intro q
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨v,⟨hv,_⟩,rfl⟩
    exact ⟨v,hv,rfl⟩
  · rw [← abelian_image_span d H hc L hh he]
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨v,hv,rfl⟩,hl⟩
    have hker := hc.inter (onGroup_ker d d.av.semiData d.p)
    obtain ⟨m,hm,z,hz,h0,hp⟩ := lift_multiple d
      (onGroup d d.av.semiData d.p) (d.p.d q) (d.A.exp q) (lattice_countable d.A)
      (fun w => AGp.pt_exp d.p w) H hker L hh he hv (AGp.mem_lattice.mp hl)
    let S := Submodule.span ℝ ((d.p.d q) '' {v | v ∈ L ∧ v ∈ G.lattice q})
    have h : d.p.d q z ∈ S := Submodule.subset_span ⟨z,⟨hz,AGp.mem_lattice.mpr h0⟩,rfl⟩
    rw [hp, ← Nat.cast_smul_eq_nsmul ℝ] at h
    change d.p.d q v ∈ S
    simpa only [inv_smul_smul₀ (show (m : ℝ) ≠ 0 by positivity)] using S.smul_mem (m : ℝ)⁻¹ h

#print axioms abelian_span
end JSP1045
