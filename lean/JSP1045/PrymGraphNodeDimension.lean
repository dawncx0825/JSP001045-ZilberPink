import JSP1045.PrymGraphRestrict

/-! The dimension of the kernel of the forgetful map for a
nonempty finite set of nodes on a connected normalization. -/
noncomputable section
set_option maxHeartbeats 230000
namespace JSP1045.Prym
open AlgebraicGeometry CategoryTheory Function Module
open OAI.NumberTheory.Transcendence Betti Cell

theorem PathShear.node_dimension {U T : Type} [TopologicalSpace U] [TopologicalSpace T]
    [PathConnectedSpace U] [DiscreteTopology T] [Finite T] [Nonempty T] (u : C(T,U)) :
    finrank ℚ (LinearMap.ker (πH ℚ u 1)) + 1 = Nat.card T := by
  classical
  let := Fintype.ofFinite T
  let t := Classical.arbitrary T
  let l : ℚ →ₗ[ℚ] (T → ℚ) := {
    toFun a := fun _ => a
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  have inj : Function.Injective l := fun _ _ h => congrFun h t
  let f := boundary ℚ u
  have ker : f.ker = l.range := by
    ext w
    rw [LinearMap.mem_ker,show f = boundary ℚ u from rfl,boundary_kernel]
    exact ⟨fun h => ⟨w t,funext (h t)⟩,fun ⟨_,h⟩ => h ▸ fun _ _ => rfl⟩
  have sur : Function.Surjective f := boundary_surjective
  have h := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,ker,LinearMap.finrank_range_of_inj inj,
    finrank_self,finrank_pi,← Nat.card_eq_fintype_card] at h
  exact h

theorem Central.forget_dimension {S : Scheme.{0}} {D X : SFT S} (s : S.pt ℂ) (u : D ⟶ X)
    [PathConnectedSpace (X.pt s)] [DiscreteTopology (D.pt s)] [Finite (D.pt s)] [Nonempty (D.pt s)] :
    finrank ℚ (LinearMap.ker (forgetB s ℚ 1 u)) + 1 = Nat.card (D.pt s) := by
  let b := pairB s ℚ 1 u
  have eq (v) : πH ℚ (u.an s) 1 (b v) = singleB s ℚ 1 X (forgetB s ℚ 1 u v) := πH_pairB ..
  have h : (LinearMap.ker (forgetB s ℚ 1 u)).map b.toLinearMap = LinearMap.ker (πH ℚ (u.an s) 1) := by
    ext v
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact (eq x).trans ((congrArg (singleB s ℚ 1 X) (LinearMap.mem_ker.mp hx)).trans (map_zero _))
    intro hv
    obtain ⟨x,rfl⟩ := b.surjective v
    exact ⟨x,(singleB s ℚ 1 X).injective ((eq x).symm.trans
      ((LinearMap.mem_ker.mp hv).trans (map_zero _).symm)),rfl⟩
  rw [(Submodule.equivMapOfInjective b.toLinearMap b.injective _).finrank_eq,h]
  exact PathShear.node_dimension _

end JSP1045.Prym
#print axioms JSP1045.Prym.Central.forget_dimension
