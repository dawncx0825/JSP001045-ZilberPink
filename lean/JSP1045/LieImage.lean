import JSP1045.EmbeddedGroup
import OAI.AlgebraicGeometry.ZilberPink.AG.Connectivity
import OAI.NumberTheory.Transcendence.MixedTate.AV.Lattice

/-! Lie subspaces of algebraic subgroups, without choosing a quotient group. -/
noncomputable section
namespace JSP1045
open CategoryTheory hiding IsConnected
open AlgebraicGeometry Set Module OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Analytic
open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.AG
attribute [local instance] expTheory

variable {G : AGp (Sp ℂ)} (d : G.SemiData) (H : AddSubgroup (Points d))

theorem lie_image (hc : ZC (H : Set (Points d))) (hi : ZI (H : Set (Points d))) :
    ∃ L : Submodule ℂ (LieG G), (∀ x ∈ H, ∃ v ∈ L, expG d v = x) ∧
      (∀ v ∈ L, expG d v ∈ H) ∧ finrank ℂ L ≤ dimZ (H : Set (Points d)) := by
  obtain ⟨E,he⟩ := Embedded.realize d H hc
  let q := Sp.pt (.id ℂ)
  have sm : Smooth E.A.π := AGp.ExpTheory.cartier E.group
  have red : IsReduced E.A.X := Smooth.isReduced E.A.π
  let X := AG.Space E.A
  let j : X → Points d := fun x => E.hom.pt q x
  have hj : Imm j := Imm.mk E.j (fun _ => rfl) E.imm
  have im : j '' univ = (H : Set (Points d)) := (image_univ.trans he)
  have ir : ZI (univ : Set X) := hj.zi_image_iff.mp (im.symm ▸ hi)
  have conn : ConnectedSpace (E.group.pt q) := ir.connectedSpace
  let f := E.hom.d q
  refine ⟨f.range,?_,?_,?_⟩
  · intro x hx
    obtain ⟨a,rfl⟩ := he.symm.subset hx
    obtain ⟨v,rfl⟩ := AGp.surjective_exp E.group q a
    exact ⟨f v, ⟨v,rfl⟩, (AGp.pt_exp E.hom v).symm⟩
  · rintro _ ⟨v,rfl⟩
    exact he.subset ⟨E.group.exp q v,AGp.pt_exp E.hom v⟩
  · rw [← im, hj.dimZ_image]
    refine (LinearMap.finrank_range_le f).trans ?_
    obtain ⟨e,h,_⟩ := AGp.exp_chart (0 : E.group.Lie q)
    have hd : HasDim (e 0) (dimZ (univ : Set X)) :=
      (smooth_iff.mp (show Smooth (model X).π from sm) (e 0)).hasDim ir
    exact ((pureDim_model _ _).unique ((e.hasDim_iff h).mp hd)).le

/-- The component through zero is a subgroup. Every point has a positive
multiple there, including when the original subgroup is disconnected. -/
theorem subgroup_component (hc : ZC (H : Set (Points d))) :
    ∃ K : AddSubgroup (Points d), K ≤ H ∧ ZI (K : Set (Points d)) ∧ ZC (K : Set (Points d)) ∧
      ∀ x ∈ H, ∃ m : ℕ, 0 < m ∧ m • x ∈ K := by
  classical
  obtain ⟨A,hA,h0⟩ := exists_mem_comp (show (0 : Points d) ∈ (H : Set (Points d)) from H.zero_mem)
  have maximal {B : Set (Points d)} (i : ZI B) (s : B ⊆ H) (z : 0 ∈ B) : B ⊆ A := by
    obtain ⟨C,c,bc⟩ := i.exists_comp s
    exact (components_eq_on_subgroup d H c hA (bc z) h0) ▸ bc
  have add : sumImage d A A ⊆ A := maximal (sum_zi d hA.zi hA.zi)
    (by rintro _ ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩; exact H.add_mem (hA.subset hx) (hA.subset hy))
    ⟨(0,0),⟨h0,h0⟩,zero_add _⟩
  obtain ⟨K,hK⟩ := subgroup_of_add d hA.zi (hA.zc hc) h0
    (fun x hx y hy => add ⟨(x,y),⟨hx,hy⟩,rfl⟩)
  refine ⟨K,show (K : Set (Points d)) ⊆ H from hK.symm ▸ hA.subset,
    hK.symm ▸ hA.zi,hK.symm ▸ hA.zc hc,?_⟩
  intro x hx
  choose B hB b using fun n : ℕ =>
    exists_mem_comp (show n • x ∈ (H : Set (Points d)) from H.nsmul_mem hx n)
  obtain ⟨m,n,hmn,he⟩ := (finite_comp (H : Set (Points d))).exists_lt_map_eq_of_forall_mem
    (f := B) hB
  have t : (fun y => y + -(m • x)) '' B m ⊆ A := maximal
    ((hB m).zi.image (translate_morph d _))
    (by rintro _ ⟨v,hv,rfl⟩; exact H.add_mem ((hB m).subset hv) (H.neg_mem (H.nsmul_mem hx m)))
    ⟨_,b m,add_neg_cancel _⟩
  refine ⟨n-m,by omega,?_⟩
  change _ ∈ (K : Set (Points d))
  rw [hK, sub_nsmul _ hmn.le]
  exact t ⟨_,he.symm ▸ b n,rfl⟩

end JSP1045
