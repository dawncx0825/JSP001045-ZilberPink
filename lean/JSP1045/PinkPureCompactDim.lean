import JSP1045.PinkPureBranch
import JSP1045.PinkGrowthFrame
import OAI.AlgebraicGeometry.ZilberPink.AG.CPSlice
import OAI.AlgebraicGeometry.ZilberPink.AG.Projective

/-! A holomorphic map into a quasi-projective target whose entire range is
realised on a compact subset satisfies the dimension bound by finite jets.
No algebraic model for the domain is used. -/
noncomputable section
namespace JSP1045.PinkBridge
open OAI.AlgebraicGeometry.ZilberPink AG
open OAI.NumberTheory.Transcendence Analytic
open _root_.AlgebraicGeometry PSpace Set Metric Filter Topology
open JSP1045.PinkGrowth

variable {X : Type} [TopologicalSpace X] [Plots X] {J : Type} [Fintype J]
    {d : ℕ} {f : X → CP J}

private theorem local_rep {x : X} (h : HasDim x d) (a : HolAt f x) :
    ∃ r : Cn d → J → ℂ, (∀ z, ‖z‖ ≤ 2 → HolAt r z ∧ 1/2 < ‖r z‖ ∧ ‖r z‖ < 2 ∧
      ∃ y, Rep (f y) (r z)) ∧ ∀ᶠ y in 𝓝 x, ∃ z, ‖z‖ ≤ 1 ∧ Rep (f y) (r z) := by
  obtain ⟨v,q,n⟩ := CP.exists_rep_norm (f x) (by norm_num : (0:ℝ) < 1)
  obtain ⟨u,hu,e,w⟩ := CP.exists_regAt_rep a q
  have z : ‖u x‖ = 1 := by rw [e,n]
  have b : ∀ᶠ y in 𝓝 x, 1/2 < ‖u y‖ ∧ ‖u y‖ < 2 :=
    hu.continuousAt.norm.eventually (Ioo_mem_nhds (show 1/2 < ‖u x‖ by rw [z]; norm_num) (show ‖u x‖ < 2 by rw [z]; norm_num))
  obtain ⟨c,hc⟩ := h
  have t : c x ∈ c.target := c.map_source hc
  have ih : Tendsto c.symm (𝓝 (c x)) (𝓝 x) := by
    have i := (c.symm_regAt t).continuousAt.tendsto
    rwa [c.left_inv hc] at i
  obtain ⟨ε,p,m⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((c.open_target.eventually_mem t).and (ih.eventually (hu.eventually.and (b.and w))))
  let s : ℂ := ((ε/2 : ℝ) : ℂ)
  have sn : ‖s‖ = ε/2 := by simp [s,p.le]
  have sp : s ≠ 0 := norm_pos_iff.mp (sn.symm ▸ (by positivity : 0 < ε/2))
  let g (z : Cn d) := c x + s • z
  refine ⟨u ∘ c.symm ∘ g,fun z hz => ?_,?_⟩
  · have hb : g z ∈ closedBall (c x) ε := by
      rw [mem_closedBall,dist_eq_norm]
      simp only [g,add_sub_cancel_left,norm_smul,sn]
      nlinarith
    obtain ⟨ht,hu',⟨lo,hi⟩,r⟩ := m hb
    have hg : HolAt g z := holAt_of_analyticAt ((show AnalyticAt ℂ (fun _ : Cn d => c x) z from analyticAt_const).add
      ((show AnalyticAt ℂ (fun _ : Cn d => s) z from analyticAt_const).smul analyticAt_id))
    exact ⟨hu'.comp (f := c.symm ∘ g) ((c.symm_regAt ht).comp hg),lo,hi,_,r⟩
  · have cont : ContinuousAt (fun y => s⁻¹ • (c y - c x)) x :=
      by have h := c.continuousAt hc; fun_prop
    have hn : s⁻¹ • (c x - c x) ∈ ball (0 : Cn d) 1 := by simp
    filter_upwards [cont.preimage_mem_nhds (isOpen_ball.mem_nhds hn),w,c.eventually_left_inv hc]
      with y hy r k
    refine ⟨_,(mem_ball_zero_iff.mp hy).le,?_⟩
    simp only [Function.comp_apply,g,smul_inv_smul₀ sp,add_comm (c x),sub_add_cancel,k]
    exact r

private theorem cp_bound {A : Type} [Fintype A] [Nonempty A]
    (r : A → Cn d → J → ℂ)
    (h : ∀ a z, ‖z‖ ≤ 2 → HolAt (r a) z ∧ 1/2 < ‖r a z‖ ∧ ‖r a z‖ < 2 ∧
      ∃ y, Rep (f y) (r a z))
    (c : ∀ x, ∃ a z, ‖z‖ ≤ 1 ∧ Rep (f x) (r a z)) (j : J) :
    dimZ (AG.slice j (range f)) ≤ d := by
  let F (a : A) (z : Cn d) (i : Option J) := r a z (i.getD j)
  refine frame_dim F ?_ ?_ 2 ?_
  · intro a i z hz
    exact ((h a z (by simpa using hz)).1.apply (i.getD j)).analyticAt
  · rintro v ⟨⟨_,⟨x,rfl⟩,u⟩,n⟩
    obtain ⟨a,z,hz,w⟩ := c x
    have q := AG.normVec_eq u n
    have nz := (rep_inChart w).mp q.1
    refine ⟨1,F a z,?_,nz,fun i => ?_⟩
    · simpa only [one_smul] using
        (Reach.localValue (F := F) a z 1 hz (by simp : ‖(1:ℂ)‖ ≤ 1))
    · exact ((w.mul_normVec q.1 i).symm.trans (congrArg (r a z j * ·) (congrFun q.2 i)))
  · intro a z hz
    obtain ⟨-,_,hi,y,u⟩ := h a z hz
    obtain ⟨b,v,hv,w⟩ := c y
    obtain ⟨t,ht⟩ := w.exists_unit_smul u
    have e : t.val • r b v = r a z := ht
    have lo := (h b v (hv.trans (by norm_num))).2.1
    rw [← e,norm_smul] at hi
    have m : ‖t.val‖ ≤ (2:ℝ)^2 := by nlinarith [norm_nonneg t.val]
    have g : F a z = t.val • F b v := funext fun i => congrFun e.symm (i.getD j)
    rw [g]
    exact .localValue b v _ hv m

theorem dimZ_compact_cp (x₀ : X) (dm : ∀ x : X, HasDim x d)
    (a : ∀ x, HolAt f x) {C : Set X} (k : IsCompact C)
    (cov : ∀ x, ∃ y ∈ C, f x = f y) : dimZ (range f) ≤ d := by
  classical
  choose r h w using fun x => local_rep (dm x) (a x)
  let U (x : X) := {y | ∃ z, ‖z‖ ≤ 1 ∧ Rep (f y) (r x z)}
  obtain ⟨t,-,ht⟩ := k.elim_nhds_subcover U (fun x _ => w x)
  have c (x : X) : ∃ i : t, ∃ z, ‖z‖ ≤ 1 ∧ Rep (f x) (r i.val z) := by
    obtain ⟨y,hy,e⟩ := cov x
    obtain ⟨i,hi,g⟩ := mem_iUnion₂.mp (ht hy)
    rw [e]
    exact ⟨⟨i,hi⟩,g⟩
  have : Nonempty (↥t) := ⟨(c x₀).choose⟩
  apply (dimZ_le_iff_comp d).mpr
  intro T hT
  obtain ⟨j,n⟩ := exists_slice_nonempty hT.zi.nonempty
  rw [← hT.zi.dimZ_slice n]
  exact (dimZ_mono (slice_mono j hT.subset)).trans
    (cp_bound (fun i : t => r i.val) (fun i => h i.val) c j)

theorem dimZ_compact_target {Y : Type} [Var Y] (x₀ : X) (dm : ∀ x : X, HasDim x d)
    (qp : IsQuasiProjective (model Y).π) {g : X → Y} (a : ∀ x, HolAt g x)
    {C : Set X} (k : IsCompact C) (cov : ∀ x, ∃ y ∈ C, g x = g y) :
    dimZ (range g) ≤ d := by
  obtain ⟨I,fi,j,hj⟩ := quasiProjective_iff.mp qp
  let := Fintype.ofFinite I
  rw [← hj.dimZ_image,← range_comp]
  exact dimZ_compact_cp x₀ dm (fun x => (hj.morph.holAt _).comp (a x)) k
    (fun x => by obtain ⟨y,hy,e⟩ := cov x; exact ⟨y,hy,congrArg j e⟩)

open Pink PointedDomain in
/-- The paired dimension bound in BranchBound follows automatically
whenever the source has compact arithmetic quotient. The target can
be arbitrary and neither branch needs a compact image a priori. -/
theorem CompactQuotient.bound {m n : PointedDomain} (h : CompactQuotient m)
    (B : Branch m) (A : Branch n) (f : m.Hom n) (x : m.dom) (hx : HasDim x d) :
    dimZ (range fun u => (B.f u,A.f (f.onDom u))) ≤ d := by
  let J := QGrp.Level.cut B.level f.φ A.level
  have le : J.val ≤ B.level.val := inf_le_left
  have map (g) (hg : g ∈ m.Gamma J) : f.φ g ∈ n.Gamma A.level := by
    obtain ⟨a,b,c⟩ := (mem_Gamma g).mp hg
    have z : f.φ.af (m.P.diag ⟨g,b⟩) ∈ A.level.val := c.2
    rw [f.φ.af_diag] at z
    exact (mem_Gamma _).mpr ⟨f.moves a,(f.φ.pts ℚ ⟨_,b⟩).property,z⟩
  have := m.connected
  have := m.manifold
  have dm (u : m.dom) : HasDim u d := hasDim_iff.mpr
    (((IsLocallyConstant.iff_eventually_eq _).mpr cdim_eventually).apply_eq_of_preconnectedSpace u x
      |>.trans hx.cdim_eq)
  let : CategoryTheory.MorphismProperty.IsStableUnderComposition (C := Scheme.{0}) @IsQuasiProjective :=
    ⟨fun a b ha hb => IsQuasiProjective.comp a b⟩
  have qp := prop_prod @IsQuasiProjective B.qp A.qp
  obtain ⟨C,k,hc⟩ := h.representatives J
  refine dimZ_compact_target x dm qp (fun z => (B.imm z).holAt.prodMk
    ((A.imm _).holAt.comp (f.hol z))) k (fun z => ?_)
  obtain ⟨g,hg,hz⟩ := hc z
  refine ⟨_,hz,Prod.ext (B.inv g (Gamma_mono le hg) z).symm ?_⟩
  change A.f (f.onDom z) = A.f (f.onDom (m.act g z))
  rw [f.act (m.Gamma_moves J hg), A.inv _ (map g hg)]

end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.dimZ_compact_target
#print axioms JSP1045.PinkBridge.CompactQuotient.bound
