import JSP1045.PrymFilCupNode
import JSP1045.PrymFilCupDual

/-! The graph contribution is exactly the image of local monodromy.
We use annihilators on the full smooth fiber and project a preimage
to its minus part only at the end. -/
noncomputable section
set_option maxHeartbeats 440000
namespace JSP1045.Prym.Near
open Set Function Filter Topology
open OAI.NumberTheory.Transcendence Betti
open Corners Corners.Comparison
variable {M : Type} [TopologicalSpace M] [T2Space M] {p : C(M,ℂ)} {d : C(M,M)}
    {E N : Set M} {V : Set ℂ} {ε : ℝ} {C : Corners p d E N}

lemma minus_image (B : C.Comparison V ε) (e : ∀ x, p (d x) = p x)
    (iv : Involutive d) (x : minusSpace d e ε) (h : x.val ∈ B.delta.range) :
    x ∈ (B.logMinus e).range := by
  obtain ⟨z,hz⟩ := h
  let W := along d e ε
  have w : W (W z) = z := by
    unfold W along
    rw [← pullH_comp_apply]
    have id : (onLevel (U := {(ε:ℂ)}) d e).comp (onLevel d e) = .id _ :=
      ContinuousMap.ext fun t => Subtype.ext (iv t.val)
    rw [id,pullH_id];rfl
  let y := (2:ℚ)⁻¹ • (z - W z)
  have hy : y ∈ minusSpace d e ε := by
    rw [in_minus]
    change W y = -y
    unfold y
    rw [map_smul,map_sub,w,← neg_sub z,smul_neg]
  have f : B.delta (W z) = W (B.delta z) := by
    change B.T (W z) - W z = W (B.T z - z)
    rw [map_sub,B.tr.commute]
  refine ⟨⟨y,hy⟩,Subtype.ext ?_⟩
  change B.delta y = x.val
  have wx : W x.val = -x.val := (in_minus e _).mp x.prop
  unfold y
  rw [map_smul,map_sub,f,hz,wx,sub_neg_eq_add,← two_smul ℚ,inv_smul_smul₀ (by norm_num)]

lemma Nodal.cup_shrink (h : Nodal p N) (hv : V ∈ 𝓝 (0:ℂ)) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ S : H p 0 →ₗ[ℚ] H p ε, Specializes p V ε S →
      ∀ x y, cupH (show (1:ℤ)+1=2 by decide) x y = 0 →
        cupH (show (1:ℤ)+1=2 by decide) (S x) (S y) = 0 := by
  obtain ⟨U,hu,test⟩ := h.admits
  obtain ⟨W,hw,cl,f⟩ := exists_mem_nhds_isClosed_subset (inter_mem hu hv)
  filter_upwards [test W (f.trans inter_subset_left) hw cl,h.cup_zero hw cl] with ε a c
  obtain ⟨_,r⟩ := a
  exact fun S hS => c S (hS.shrink r (f.trans inter_subset_right))
end JSP1045.Prym.Near

namespace JSP1045.Prym.Central
open AlgebraicGeometry CategoryTheory Function Set Filter _root_.Topology
open OAI.NumberTheory.Transcendence Betti Cell
open Near Near.Corners Near.Corners.Comparison
variable {T : Scheme.{0}} {X : SFT T} {L : X.X.Line} {a : X.X.Raw}
    (D : DoubleCover L (a^2)) (ha : L.Reg a) (s : T.pt ℂ)
    [DiscreteTopology ((nodes (X := X) D ha).pt s)]
    {M : Type} [TopologicalSpace M] [T2Space M] {p : C(M,ℂ)} {d : C(M,M)}
    {E N : Set M} {V : Set ℂ} {ε : ℝ} {C : Corners p d E N}
    (h : (total D ha).pt s ≃ₜ fiber p 0)
    (e : ∀ x, p (d x) = p x)
    (deck : ∀ z, h ((switch D ha).an s z) = onLevel (U := {(0:ℂ)}) d e (h z))

theorem graph_image [Smooth X.π] (dim : ∀ x, X.π.rdim x = 1)
    (nod : Nodal p N) (iv : Involutive d) (sw : ∀ x ∈ N, SwapChart p d x)
    (two : TwoComponents p) (hv : V ∈ 𝓝 (0:ℂ)) (C : Corners p d E N) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, CurveDual (fiber p ε) → ∀ B : C.Comparison V ε,
      (B.logMinus e).range = (LinearMap.ker (forgetB s ℚ 1 (glue D ha))).map
        (specializeMinus D ha s h e deck B) := by
  filter_upwards [nod.range_eq_ker sw two hv,nod.smooth_variation iv e sw hv,nod.cup_shrink hv,
    graph_bounds D ha s h e deck dim nod iv sw two hv C] with ε ex variation cup bounds
  intro dual B
  refine le_antisymm (bounds B).2.2.2.1 ?_
  have k : B.S.range = B.delta.ker := ex B.S B.spec B.T B.tr
  rintro _ ⟨z,hz,rfl⟩
  apply minus_image B e iv
  apply dual B.delta
  · intro x y hy
    obtain ⟨a,ea⟩ := (k.ge (B.nil x))
    obtain ⟨b,rfl⟩ := (k.ge hy)
    have kill := variation B.S B.spec B.T B.tr a ⟨x,ea.symm⟩
    rw [← ea]
    exact cup _ B.spec _ _ (puncture_cup D ha s h dim nod.finite a b kill)
  intro y hy
  obtain ⟨b,rfl⟩ := k.ge hy
  exact cup _ B.spec _ _ (graph_cup D ha s h z hz b)

end JSP1045.Prym.Central
#print axioms JSP1045.Prym.Central.graph_image
