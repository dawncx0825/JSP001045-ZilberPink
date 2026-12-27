import JSP1045.PrymDivOpenExact
import JSP1045.PrymFilCupGraph
import JSP1045.PrymFilCupStar

/-! The two monodromy steps exactly match the two mixed weights.
This also records shear on the same rational graph. -/
noncomputable section
set_option maxHeartbeats 410000
namespace JSP1045.Prym.Central
open AlgebraicGeometry CategoryTheory Function Set Matrix Filter _root_.Topology Module
open OAI.NumberTheory.Transcendence Betti Cell
open Near Near.Corners Near.Corners.Comparison

variable {S : Scheme.{0}} {X Y : SFT S} {L : Y.X.Line} {a : Y.X.Raw}
    (D : DoubleCover L (a^2)) (ha : L.Reg a) (i : X ⟶ Y)
    (E : DoubleCover (i.hom.lineMap L) ((i.hom.rawMap a)^2))
    {j : total (X := X) E (ha.pull i.hom) ⟶ total (X := Y) D ha}
    (h : Over D ha i.hom E j.hom) (s : S.pt ℂ)
    {M : Type} [TopologicalSpace M] [T2Space M] {p : C(M,ℂ)} {d : C(M,M)}
    {P N : Set M} {V : Set ℂ}
    (k : (total (X := Y) D ha).pt s ≃ₜ fiber p 0)
    (g : (total (X := X) E (ha.pull i.hom)).pt s ≃ₜ punct p P)
    (comm : ∀ v, (g v).val = (k (j.an s v)).val)
    (e : ∀ x, p (d x) = p x)
    (deck : ∀ z, k ((switch D ha).an s z) = onLevel (U := {(0:ℂ)}) d e (k z))

    {n r : Type} [Fintype n] [Fintype r]

include h comm deck in
theorem graph_exact [Smooth Y.π] [IsOpenImmersion i.hom]
    [DiscreteTopology ((nodes (X := Y) D ha).pt s)] (dim : ∀ x, Y.π.rdim x = 1)
    (nod : Nodal p N) (iv : Involutive d) (sw : ∀ x ∈ N, SwapChart p d x)
    (two : TwoComponents p) (hv : V ∈ 𝓝 (0:ℂ)) (C : Corners p d P N)
    (θ : (n → ℚ) ≃ₗ[ℚ] (pair (glue E (ha.pull i.hom))).HB s ℚ 1)
    (L : Matrix r r ℚ) (G : (r → ℚ) → (n → ℚ) → Prop) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, CurveDual (fiber p ε) → ∀ (B : C.Comparison V ε)
      (φ : (r → ℚ) ≃ₗ[ℚ] minusSpace d e ε),
      (∀ v, φ (L *ᵥ v) = B.logMinus e (φ v)) →
      (∀ v w, G v w ↔ B.Rel (φ v).val (moved E (ha.pull i.hom) s g (θ w))) →
      ∀ v w, G v w →
      let u := forgetB s ℚ 1 (glue E (ha.pull i.hom)) (θ w)
      G (L *ᵥ v) 0 ∧ (v ∈ L.mulVecLin.range ↔ u = 0) ∧
        (L *ᵥ v = 0 ↔ u ∈ (pullB s ℚ 1 (singleMap i)).range) := by
  filter_upwards [graph_bounds D ha s k e deck dim nod iv sw two hv C,
    graph_image D ha s k e deck dim nod iv sw two hv C] with ε bd im
  intro dual B φ log read v w rel
  obtain ⟨_,one,_,nil,ker⟩ := bd B
  have a := (read v w).mp rel
  have fwd := rel_weights D ha i E (j := j) h s k g comm iv e B deck one nil _ _ a
  have bwd := rel_opposite D ha i E (j := j) h s k g comm iv e B deck one (im dual B) ker _ _ a
  refine ⟨?_,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rw [read,log,map_zero,map_zero,Corners.Comparison.Rel,map_zero]
    change 0 = C.cut ε (B.T (φ v).val - (φ v).val)
    rw [map_sub,← B.commute,← show B.embed _ = _ from a,B.embed_fixed,sub_self]
  · rintro ⟨x,rfl⟩
    exact fwd.1 ⟨φ x,(log x).symm⟩
  · intro h0
    obtain ⟨x,eq⟩ := bwd.1 h0
    obtain ⟨y,rfl⟩ := φ.surjective x
    exact ⟨y,φ.injective ((log y).trans eq)⟩
  · intro h1
    exact fwd.2 ((log v).symm.trans ((congrArg φ h1).trans (map_zero φ)))
  · intro h1
    exact φ.injective ((log v).trans ((bwd.2 h1).trans (map_zero φ).symm))

end JSP1045.Prym.Central
#print axioms JSP1045.Prym.Central.graph_exact
