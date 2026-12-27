import JSP1045.PrymRationalDirection
import JSP1045.PrymNodeSections

/-! The two separating directions for *all* nodes can be rational.
This preserves every point of the original parameter base, including
a distinguished point that is not generic. -/
noncomputable section
namespace JSP1045.Prym.NodeOrbit
open AlgebraicGeometry CategoryTheory Set Scheme SFT
open OAI.NumberTheory.Transcendence
local notation "ρ" => algebraMap ℚ ℂ

variable {ι : Type} {X : SchFT ℂ} {n : ℕ}

private def pointEval (D : Embedding X ι) (p : X.ratPt) :
    MvPolynomial ι ℂ →ₗ[ℂ] ℂ where
  toFun P := p.val.eval (D.eval P)
  map_add' _ _ := by rw [Embedding.eval,map_add,map_add]; rfl
  map_smul' a P := by
    simp only [MvPolynomial.smul_eq_C_mul,Embedding.eval,map_mul,Hom.polyRaw_C,
      Hom.eval_spCoord,p.prop,Sp.toRingHom_pt,RingHom.id_apply,
      smul_eq_mul]

variable [Finite ι] [Smooth X.π]

theorem rational_pair (D : Embedding X ι) (dim : ∀ x, X.π.rdim x = 1)
    {T : Set X.ratPt} (ht : T.Finite) (high : 2 < n) :
    ∃ c d : MvPolynomial ι ℚ, c.IsHomogeneous n ∧ d.IsHomogeneous n ∧
      (∀ p ∈ T, p.val.eval (D.eval (MvPolynomial.map ρ d)) ≠ 0) ∧
      ∀ p ∈ T, ∀ q ∈ T, p ≠ q →
        p.val.eval (D.eval (MvPolynomial.map ρ c)) * q.val.eval (D.eval (MvPolynomial.map ρ d)) -
        p.val.eval (D.eval (MvPolynomial.map ρ d)) * q.val.eval (D.eval (MvPolynomial.map ρ c)) ≠ 0 := by
  classical
  let := ht.fintype
  obtain ⟨w⟩ := directions D dim finite_empty ht (by simp) (n := n) (by simpa using high)
  let L (p : T) := pointEval D p.val
  let J := {t : T × T // t.1.val ≠ t.2.val}
  let A : T ⊕ J → MvPolynomial ι ℂ →ₗ[ℂ] ℂ := Sum.elim L (fun t =>
    (L t.val.1 w.c) • L t.val.2 - (L t.val.2 w.c) • L t.val.1)
  have ok (i) : A i w.d ≠ 0 := by
    rcases i with p|⟨⟨p,q⟩,h⟩
    · exact w.den _ p.prop
    · change L p w.c * L q w.d - L q w.c * L p w.d ≠ 0
      rw [mul_comm (L q w.c)]
      exact w.sep _ p.prop _ q.prop h
  obtain ⟨d,hd,pd⟩ := rational_direction w.hd A ok
  let v := MvPolynomial.map ρ d
  let B (t : J) := (L t.val.2 v) • L t.val.1 - (L t.val.1 v) • L t.val.2
  have ok' (t : J) : B t w.c ≠ 0 := by
    obtain ⟨⟨p,q⟩,h⟩ := t
    change L q v * L p w.c - L p v * L q w.c ≠ 0
    rw [mul_comm (L q v),mul_comm (L p v)]
    exact pd (.inr ⟨(p,q),h⟩)
  obtain ⟨c,hc,pc⟩ := rational_direction w.hc B ok'
  refine ⟨c,d,hc,hd,fun p hp => pd (.inl ⟨p,hp⟩),fun p hp q hq h => ?_⟩
  rw [mul_comm _ (q.val.eval (D.eval (MvPolynomial.map ρ d)))]
  exact pc ⟨(⟨p,hp⟩,⟨q,hq⟩),h⟩

end JSP1045.Prym.NodeOrbit
#print axioms JSP1045.Prym.NodeOrbit.rational_pair
