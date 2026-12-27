import JSP1045.PrymSpanCompare

/-! The specialization relation is stable under the full one-parameter
unipotent action, including after extension from the rationals to ℚ₂. -/
noncomputable section
namespace JSP1045.Prym.Near.Corners.Comparison
open Matrix Function Set
open OAI.NumberTheory.Transcendence Betti
local notation "L" => ℚ_[2]
local notation "ρ" => algebraMap ℚ L

variable {X : Type} [TopologicalSpace X] [T2Space X] {p : C(X,ℂ)} {d : C(X,X)}
    {D N : Set X} {ε : ℝ} {V : Set ℂ} {C : Corners p d D N}
    (B : C.Comparison V ε) (e : ∀ x, p (d x) = p x)
    {m n : Type} [Fintype m] [Fintype n]
    (u : (m → ℚ) ≃ₗ[ℚ] minusSpace d e ε)
    (j : (n → ℚ) →ₗ[ℚ] partH p D)
    {g : (m → ℚ) → (n → ℚ) → Prop}
    (eq : ∀ v w, g v w ↔ B.Rel (u v).val (j w))

include eq in
theorem span_shear {R : Matrix m m ℚ} {A : Matrix m m L}
    (log : ∀ v, u (R *ᵥ v) = B.logMinus e (u v)) (h : A = -(R.map ρ))
    (v : m → L) (w : n → L) (z : (v,w) ∈ spanGraph g) (a : L) :
    (v + a • (A *ᵥ v),w) ∈ spanGraph g := by
  have rel (x : m → ℚ) (y : n → ℚ) (r : g x y) : g (R *ᵥ x) ((0 : Matrix n n ℚ) *ᵥ y) := by
    have w := (eq x y).mp r
    rw [eq,log,zero_mulVec,map_zero,Rel,map_zero]
    change 0 = C.cut ε (B.T (u x).val - (u x).val)
    rw [map_sub,← B.commute,← show B.embed (j y) = _ from w,B.embed_fixed,sub_self]
  have k := spanGraph.move (S := R) (T := 0) rel z
  rw [Matrix.map_zero _ (_root_.map_zero _),zero_mulVec] at k
  have t := (spanGraph g).add_mem z ((spanGraph g).smul_mem (-a) k)
  rw [h,neg_mulVec,smul_neg]
  change (v + (-a) • (R.map ρ *ᵥ v), w + (-a) • (0 : n → L)) ∈ spanGraph g at t
  rw [smul_zero,add_zero,neg_smul] at t
  exact t

end JSP1045.Prym.Near.Corners.Comparison
#print axioms JSP1045.Prym.Near.Corners.Comparison.span_shear
