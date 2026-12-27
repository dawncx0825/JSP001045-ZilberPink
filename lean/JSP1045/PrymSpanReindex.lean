import JSP1045.PrymNearSpan

/-! A rational change of the first marking commutes with extension
of the observed relation to dyadic coefficients. -/
noncomputable section
namespace JSP1045.Prym.Near.spanGraph
open Function Matrix
local notation "L" => ℚ_[2]
local notation "ρ" => algebraMap ℚ L
variable {m n k : Type} [Fintype m] [Fintype n]

omit [Fintype m] in
theorem first {g : (n → ℚ) → (k → ℚ) → Prop}
    {h : (m → ℚ) → (k → ℚ) → Prop} (C : Matrix m n ℚ)
    (t : ∀ v w, g v w → h (C *ᵥ v) w) (v : n → L) (w : k → L)
    (a : (v,w) ∈ spanGraph g) : (C.map ρ *ᵥ v,w) ∈ spanGraph h := by
  let f := (C.map ρ).mulVecLin.prodMap (LinearMap.id (R := L) (M := k → L))
  have l : spanGraph g ≤ (spanGraph h).comap f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,y,r,rfl⟩
    refine Submodule.subset_span (s := {p | ∃ v w, h v w ∧ p = (ρ ∘ v,ρ ∘ w)})
      (R := L) (a := f (ρ ∘ x,ρ ∘ y)) ⟨_,_,t x y r,?_⟩
    exact Prod.ext (funext ((ρ).map_mulVec C x)).symm rfl
  exact l a

theorem relabel (g : (m → ℚ) → (k → ℚ) → Prop) (C : Matrix m n ℚ)
    (c : Bijective C.mulVec) (v : n → L) (w : k → L) :
    (C.map ρ *ᵥ v,w) ∈ spanGraph g ↔ (v,w) ∈ spanGraph (fun x y => g (C *ᵥ x) y) := by
  classical
  let e := LinearEquiv.ofBijective C.mulVecLin c
  let D := LinearMap.toMatrix' e.symm.toLinearMap
  have dc (x) : D *ᵥ (C *ᵥ x) = x := by
    rw [show D = LinearMap.toMatrix' e.symm.toLinearMap from rfl,LinearMap.toMatrix'_mulVec]
    exact e.symm_apply_apply _
  have cd (x) : C *ᵥ (D *ᵥ x) = x := by
    rw [show D = LinearMap.toMatrix' e.symm.toLinearMap from rfl,LinearMap.toMatrix'_mulVec]
    exact e.apply_symm_apply _
  have d : D * C = 1 := by
    apply Matrix.mulVec_injective
    funext x
    rw [← mulVec_mulVec,dc,one_mulVec]
  refine ⟨fun a => ?_,first C (fun _ _ h => h) v w⟩
  have b := first (g := g) (h := fun x y => g (C *ᵥ x) y) D
    (fun x y h => by rw [cd];exact h) _ _ a
  rw [mulVec_mulVec,← Matrix.map_mul,d,Matrix.map_one _ (_root_.map_zero _) (_root_.map_one _),
    one_mulVec] at b
  exact b

end JSP1045.Prym.Near.spanGraph
#print axioms JSP1045.Prym.Near.spanGraph.relabel
