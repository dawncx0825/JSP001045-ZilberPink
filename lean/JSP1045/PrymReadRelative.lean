import JSP1045.PrymNearbyMinus

/-! A quotient of the boundary, with its defining equality on representatives. -/
noncomputable section
namespace JSP1045.Prym.Near.Corners.Comparison
open Set Function
open OAI.NumberTheory.Transcendence Betti MumfordTate.M

variable {X : Type} [TopologicalSpace X] [T2Space X] {p : C(X,ℂ)} {d : C(X,X)}
    {D N : Set X} {ε : ℝ} {V : Set ℂ} {C : Corners p d D N}
    (L : C.Comparison V ε) (hd : Involutive d) (e : ∀ x, p (d x) = p x)
    {M : Type} [AddCommGroup M] [Module ℚ M]

theorem read_relative (j : M →ₗ[ℚ] partH p D)
    (inj : Injective j) (r : ∀ y, y ∈ range j ↔ C.tau hd e y = -y) :
    ∃ q : Boundary (L.variation e) →ₗ[ℚ] M, Surjective q ∧
      ∀ u, j (q (project (L.variation e) u)) = L.readCut hd e u.1 := by
  obtain ⟨k,hk⟩ := j.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  have left (m : M) : k (j m) = m := DFunLike.congr_fun hk m
  let f := k.comp (L.readCut hd e)
  have sur : Surjective f := by
    intro m
    obtain ⟨x,hx⟩ := L.read_onto hd e (j m) ((r _).mp ⟨m,rfl⟩)
    exact ⟨x,(congrArg k hx).trans (left _)⟩
  have kill (x) : f (L.variation e x) = 0 := by
    unfold f; rw [LinearMap.comp_apply,L.read_kills,map_zero]
  refine ⟨topMap f kill,topMap_surjective f kill sur,fun u => ?_⟩
  change j (k (L.readCut hd e u.1)) = L.readCut hd e u.1
  obtain ⟨m,hm⟩ := (r _).mpr (L.read_anti hd e u.1)
  rw [← hm,left]

end JSP1045.Prym.Near.Corners.Comparison
#print axioms JSP1045.Prym.Near.Corners.Comparison.read_relative
