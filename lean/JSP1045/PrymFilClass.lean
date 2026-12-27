import JSP1045.PrymFilCupGraph

/-! Rational logarithm coordinates of whole central graph classes. -/
noncomputable section
set_option maxHeartbeats 400000
namespace JSP1045.Prym.Central
open AlgebraicGeometry CategoryTheory Function Set Filter _root_.Topology
open OAI.NumberTheory.Transcendence Betti Cell
open Matrix Near Near.Corners Near.Corners.Comparison
variable {T : Scheme.{0}} {X : SFT T} {L : X.X.Line} {a : X.X.Raw}
    (D : DoubleCover L (a^2)) (ha : L.Reg a) (s : T.pt ℂ)
    [DiscreteTopology ((nodes (X := X) D ha).pt s)]
    {M : Type} [TopologicalSpace M] [T2Space M] {p : C(M,ℂ)} {d : C(M,M)}
    {E N : Set M} {V : Set ℂ} {ε : ℝ} {C : Corners p d E N}
    (h : (total D ha).pt s ≃ₜ fiber p 0)
    (e : ∀ x, p (d x) = p x)
    (deck : ∀ z, h ((switch D ha).an s z) = onLevel (U := {(0:ℂ)}) d e (h z))

include deck in
theorem graph_coords {m : Type} [Fintype m] [Smooth X.π] (dim : ∀ x, X.π.rdim x = 1)
    (nod : Nodal p N) (iv : Involutive d) (sw : ∀ x ∈ N, SwapChart p d x)
    (two : TwoComponents p) (hv : V ∈ 𝓝 (0:ℂ)) (C : Corners p d E N) :

    ∀ᶠ ε : ℝ in 𝓝[>] 0, CurveDual (fiber p ε) → ∀ (B : C.Comparison V ε)
      (u : (m → ℚ) ≃ₗ[ℚ] minusSpace d e ε) (P : Matrix m m ℚ),
      (∀ v, u (P *ᵥ v) = B.logMinus e (u v)) →
      ∀ z : (pair (glue D ha)).HB s ℚ 1, forgetB s ℚ 1 (glue D ha) z = 0 → z ≠ 0 →
      ∀ x, (u x).val = B.S (moved D ha s h z) →
        x ≠ 0 ∧ P *ᵥ x = 0 ∧ x ∈ P.mulVecLin.range := by
  filter_upwards [graph_image D ha s h e deck dim nod iv sw two hv C] with ε ex
  intro dual B u P log z zero ne x spec
  have eq : specializeMinus D ha s h e deck B z = u x := Subtype.ext spec.symm
  have im : u x ∈ (B.logMinus e).range := by
    rw [ex dual B]
    exact ⟨z,zero,eq⟩
  obtain ⟨t,ht⟩ := im
  refine ⟨?_,?_,u.symm t,u.injective ?_⟩
  · intro hx
    rw [hx,map_zero] at spec
    exact ne ((moved_spec D ha s h _ deck).1 (B.spec.inj (by rw [map_zero,map_zero]; exact spec.symm)))
  · apply u.injective
    rw [log,← ht,B.log_sq,map_zero]
  · rw [Matrix.mulVecLin_apply,log,u.apply_symm_apply,ht]
end JSP1045.Prym.Central
#print axioms JSP1045.Prym.Central.graph_coords
