import JSP1045.PrymNormalizeExact
import JSP1045.PrymFilCupTube

/-! On a nodal union of two smooth curves, a central graph class
pairs to zero with all of H¹. The same is true of any class supported
at finitely many points. -/
noncomputable section
set_option maxHeartbeats 390000
namespace JSP1045.Prym.Central
open AlgebraicGeometry CategoryTheory Function Set Filter _root_.Topology
open OAI.NumberTheory.Transcendence Betti Cell Analytic
open Near

lemma zero_discrete {Y : Type} [TopologicalSpace Y] [DiscreteTopology Y] :
    Subsingleton (cohom ℚ Y 1) := by
  refine ⟨fun a b => loopValue_ext fun y p => ?_⟩
  have h : p = Path.refl y := by
    ext i
    exact (isPreconnected_range p.continuous).subsingleton
      (mem_range_self i) ⟨0,p.source⟩
  rw [h,loopValue_refl,loopValue_refl]

variable {T : Scheme.{0}} {X : SFT T} {L : X.X.Line} {a : X.X.Raw}
    (D : DoubleCover L (a^2)) (ha : L.Reg a) (s : T.pt ℂ)
    [DiscreteTopology ((nodes (X := X) D ha).pt s)]
    {M : Type} [TopologicalSpace M] {p : C(M,ℂ)}
    (h : (total D ha).pt s ≃ₜ fiber p 0)
local notation "c" => (show (1:ℤ)+1=2 by decide)

lemma branch_cup (x y : cohom ℚ ((total D ha).pt s) 1)
    (l : pullH ℚ ((left D ha).an s) 1 x = 0)
    (r : pullH ℚ ((right D ha).an s) 1 x = 0) :
    cupH c x y = 0 := by
  apply (excised D ha s).joint_inj c zero_discrete
  · change pullH ℚ ((left D ha).an s) 2 (cupH c x y) = pullH ℚ ((left D ha).an s) 2 0
    rw [pullH_cupH,l,map_zero,map_zero,LinearMap.zero_apply]
  change pullH ℚ ((right D ha).an s) 2 (cupH c x y) = pullH ℚ ((right D ha).an s) 2 0
  rw [pullH_cupH,r,map_zero,map_zero,LinearMap.zero_apply]

lemma graph_cup (x : (pair (glue D ha)).HB s ℚ 1)
    (z : forgetB s ℚ 1 (glue D ha) x = 0) (y : H p 0) :
    cupH c (moved D ha s h x) y = 0 := by
  obtain ⟨b,rfl⟩ := (pullH_bijective ℚ (fromView h) h.symm.isHomeomorph 1).2 y
  rw [moved,LinearMap.comp_apply,← pullH_cupH]
  have e : right D ha ≫ switch D ha = left D ha := by
    apply SFT.Hom.ext'
    rfl
  have r := right_into s D ha x
  rw [z,map_zero] at r
  have l : pullH ℚ ((left D ha).an s) 1 (into D ha s x) = 0 := by
    have eq := ((into_spec D ha s).2 (into D ha s x)).mp ⟨x,rfl⟩
    rw [← e,SFT.comp_an,pullH_comp_apply,eq,map_neg,r,neg_zero]
  rw [branch_cup D ha s _ _ l r,map_zero]

private lemma detect_finite {M : Type} [TopologicalSpace M] [T2Space M] [Plots M] [CManifold M]
    {U : Set M} (fin : Uᶜ.Finite) (dim : ∀ x : M, 0 < cdim x) :
    Injective (pullH ℚ (subVal U) 1) := by
  refine Vanishing.Removable.injective ?_ (isClosed_compl_iff.mp fin.isClosed)
  intro x _ V hv
  obtain ⟨W,hx,o,sub,⟨e⟩⟩ := (hasDim_cdim x).disk hv
  have := e.contractibleSpace
  refine ⟨W,o.mem_nhds hx,sub,inferInstanceAs (SimplyConnectedSpace W),?_⟩
  rw [← Subtype.image_preimage_val]
  apply IsPathConnected.image _ continuous_subtype_val
  rw [← e.symm.isPathConnected_preimage,← compl_compl U,preimage_compl,preimage_compl]
  refine Set.Countable.isPathConnected_compl_of_one_lt_rank ?_
    ((fin.countable.preimage Subtype.val_injective).preimage e.symm.injective)
  apply Module.one_lt_rank_of_one_lt_finrank
  rw [← Module.finrank_mul_finrank ℝ ℂ]
  have := dim x
  simp [Cn]
  omega

include h in
lemma puncture_cup [Smooth X.π] (dim : ∀ x, X.π.rdim x = 1)
    {E : Set M} (fin : E.Finite) (x y : H p 0) (kill : puncture p E x = 0) :
    cupH c x y = 0 := by
  let g : C((total D ha).pt s,fiber p 0) := ⟨h,h.continuous⟩
  have z (j : C(X.pt s,(total D ha).pt s)) (ij : Injective j) :
      pullH ℚ j 1 (pullH ℚ g 1 x) = 0 := by
    let U := (Subtype.val ∘ g ∘ j) ⁻¹' Eᶜ
    have f : Uᶜ.Finite := by
      unfold U
      rw [preimage_compl,compl_compl]
      exact fin.preimage (Subtype.val_injective.comp (h.injective.comp ij)).injOn
    let k : C(U,punct p E) := ⟨fun v => ⟨(g (j v)).val,(g (j v)).prop,v.prop⟩,
      (continuous_subtype_val.comp (g.continuous.comp
        (j.continuous.comp continuous_subtype_val))).subtype_mk _⟩
    apply detect_finite f (fun v => by rw [Scheme.Hom.cdim_an,dim];exact zero_lt_one)
    rw [map_zero,← pullH_comp_apply,← pullH_comp_apply]
    exact (pullH_comp_apply ℚ (Support.inc (show punct p E ⊆ fiber p 0 from diff_subset))
      k x).trans ((congrArg (pullH ℚ k 1) kill).trans (map_zero _))
  apply (pullH_bijective ℚ g h.isHomeomorph 2).1
  rw [pullH_cupH,map_zero]
  refine branch_cup D ha s _ _ (z _ ?_) (z _ ?_)
  · suffices LeftInverse ((proj D ha).an s) ((left D ha).an s) from this.injective
    intro u
    apply Subtype.ext
    change D.p.pt ((bottom D ha).pt u.val) = u.val
    rw [← Scheme.pt.pt_comp,bottom_p]
    rfl
  suffices LeftInverse ((proj D ha).an s) ((right D ha).an s) from this.injective
  intro u
  apply Subtype.ext
  change D.p.pt ((top D ha).pt u.val) = u.val
  rw [← Scheme.pt.pt_comp,top_p]
  rfl

end JSP1045.Prym.Central
#print axioms JSP1045.Prym.Central.graph_cup
#print axioms JSP1045.Prym.Central.puncture_cup
