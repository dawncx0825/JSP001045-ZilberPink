import JSP1045.GaussMotion
import JSP1045.MotionPatch
import JSP1045.VelocityRank

/-! An analytic Ax-type bound for subgroups of an arbitrary complex
semiabelian variety. All dimensions are taken over the complex numbers. -/
noncomputable section
namespace JSP1045
open AlgebraicGeometry Set Filter Topology Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.AG
variable {G : AGp (Sp ℂ)} (d : G.SemiData)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedSpace ℝ E] [Plots E] [IsHolModel E]
variable {U : Set E} {u : E → LieG G} {m : ℕ}

theorem ax_patch (D : Submodule ℂ (LieG G)) (w : LieG G)
    {Z : Set (Points d)} (hi : ZI Z) (hc : ZC Z)
    (ho : IsOpen U) (hne : U.Nonempty) (ha : ∀ t ∈ U, AnalyticAt ℂ u t)
    (sub : ∀ t ∈ U, expG d (u t) ∈ Z)
    (hd : ∀ t ∈ U, ∀ V ∈ 𝓝 t, Z ⊆ zcl ((expG d ∘ u) '' V))
    (hdim : ∀ t ∈ U, m ≤ finrank ℂ (fderiv ℂ u t).range)
    (hD : ∀ t ∈ U, u t - w ∈ D) :
    ∃ (B : Submodule ℂ (LieG G)) (S : Set (Points d)), D ≤ B ∧
      m + finrank ℂ B ≤ dimZ Z + finrank ℂ D ∧
      S ⊆ Z ∧ ZK S ∧ zcl S = Z ∧ ∀ x ∈ S, ∃ v ∈ B, expG d v = x - expG d w := by
  obtain ⟨X,vX,n,j,z,hj,sm,ix,hz,hn,V,hv,ne,im⟩ := motion_patch hi hc
  have : ConnectedSpace X := ix.connectedSpace
  let f := expG d ∘ u
  obtain ⟨s,hs,hv'⟩ : ∃ s ∈ U, f s ∈ V := by
    by_contra! h
    obtain ⟨t,ht⟩ := hne
    have hh : f '' U ⊆ Vᶜ := image_subset_iff.mpr (fun a ha => h a ha)
    obtain ⟨x,hx,hx'⟩ := ne
    exact (zcl_minimal hh hv.compl (hd t ht U (ho.mem_nhds ht) hx)) hx'
  have hf : HolAt f s := (exp_iso d (u s)).holAt.comp (holAt_iff.mpr (ha s hs))
  have hfr : ∀ᶠ y in 𝓝 s, f y ∈ range j := by
    rw [im]
    exact ((ho.eventually_mem hs).mono sub).and
      (hf.continuousAt.tendsto.eventually (hv.isOpen.eventually_mem hv'))
  obtain ⟨p,hp,hj'⟩ := motion_lift hj hf hfr
  obtain ⟨A,subA,oA,sA⟩ := mem_nhds_iff.mp ((ho.eventually_mem hs).and (hp.eventually.and hj'))
  have e : ∀ y ∈ A, expG d (u y) = j (p y) := fun y hy => (subA hy).2.2.symm
  have : IsClosed (D : Set (LieG G)) := D.closed_of_finiteDimensional
  have flat (t) (ht : t ∈ A) : D.mkQ (u t) = D.mkQ w := by
    rw [← sub_eq_zero, ← map_sub]
    exact (Submodule.Quotient.mk_eq_zero D).mpr (hD t (subA ht).1)
  have const (t) (ht : t ∈ A) (y) (hy : y ∈ A) : D.mkQ (u y) = D.mkQ (u t) :=
    (flat y hy).trans (flat t ht).symm
  obtain ⟨t,ht,control⟩ := gauss_motion d D.mkQ sm hj.morph hz oA ⟨s,sA⟩
    (fun y hy => (subA hy).2.1.continuousAt) (fun y hy => (ha y (subA hy).1).continuousAt)
    e const (fun y hy => motion_dense hj ((oA.eventually_mem hy).mono fun a ha => (e a ha).symm)
      (im.subset.trans inter_subset_left) (hd y (subA hy).1))
  let R := (plane d D.mkQ j z (p t)).range
  let B := R.comap D.mkQ
  have le : D ≤ B := by
    intro v h
    change D.mkQ v ∈ R
    rw [show D.mkQ v = 0 from (Submodule.Quotient.mk_eq_zero D).mpr h]
    exact R.zero_mem
  refine ⟨B,Z ∩ V,le,?_,inter_subset_left,hc.zk.inter hv.zk,
    (hi.zcl_inter hv ne).trans hc.zcl_eq,?_⟩
  · have hr : finrank ℂ (fderiv ℂ u t).range + finrank ℂ R ≤ Fintype.card (Fin n) :=
      velocity_rank d D.mkQ hj.morph (subA ht).2.1 (hz (p t)).holIsoAt (ha _ (subA ht).1)
        ((oA.eventually_mem ht).mono e) ((oA.eventually_mem ht).mono (const t ht))
    rw [Fintype.card_fin,hn] at hr
    have hb : finrank ℂ B ≤ finrank ℂ R + finrank ℂ D := finrank_preimage_le D R
    have ht' := hdim _ (subA ht).1
    omega
  · intro x hx
    obtain ⟨y,rfl⟩ := im.symm.subset hx
    obtain ⟨v,hv,ev⟩ := control (p t) y
    refine ⟨v + (u t - w),B.add_mem hv (le (hD _ (subA ht).1)),?_⟩
    rw [map_add,ev,map_sub,e t ht,sub_add_sub_cancel]

end JSP1045
