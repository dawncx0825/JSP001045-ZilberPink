import JSP1045.PrymNearAtlas

/-! Ordinary double points in product coordinates. -/
noncomputable section
namespace JSP1045.Prym.Near
open Set Function Filter Topology
open OAI.NumberTheory.Transcendence Betti MumfordTate.M Milnor

def diagonal : (ℂ × ℂ) ≃ₜ (ℂ × ℂ) where
  toFun z := ((z.1 + z.2)/2,Complex.I*(z.1-z.2)/2)
  invFun z := (z.1-Complex.I*z.2,z.1+Complex.I*z.2)
  left_inv z := by
    apply Prod.ext
    · dsimp; linear_combination -(z.1-z.2)/2 * Complex.I_sq
    · dsimp; linear_combination (z.1-z.2)/2 * Complex.I_sq
  right_inv z := by
    apply Prod.ext
    · dsimp; ring
    · dsimp; linear_combination -z.2 * Complex.I_sq
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def sumSquares : (ℂ × ℂ) ≃ₜ Space 2 :=
  diagonal.trans (Homeomorph.finTwoArrow.symm.trans
    (EuclideanSpace.equiv (Fin 2) ℂ).symm.toHomeomorph)

lemma quad_sumSquares (z : ℂ × ℂ) : quad (sumSquares z) = z.1 * z.2 := by
  rw [quad,Fin.sum_univ_two]
  change ((z.1+z.2)/2)^2 + (Complex.I*(z.1-z.2)/2)^2 = _
  rw [div_pow,div_pow,mul_pow,Complex.I_sq]
  ring

variable {X : Type} [TopologicalSpace X] {p : C(X,ℂ)} {x : X}

lemma hasBall_of_product (e : OpenPartialHomeomorph X (ℂ × ℂ)) (hx : x ∈ e.source)
    (ez : e x = 0) (eq : ∀ z ∈ e.source, p z = (e z).1 * (e z).2) :
    HasBall p x := by
  have zero : p x = 0 := by rw [eq x hx,ez]; simp
  refine hasBall_of_morse ⟨e.trans sumSquares.toOpenPartialHomeomorph,⟨hx,trivial⟩,?_,?_⟩ zero
  · change sumSquares (e x) = _
    rw [ez]
    ext i
    fin_cases i
    · change ((0:ℂ)+0)/2 = 0
      simp
    · change Complex.I*((0:ℂ)-0)/2 = 0
      simp
  · intro z hz
    rw [zero,zero_add,eq z hz.1]
    exact (quad_sumSquares (e z)).symm

end JSP1045.Prym.Near
#print axioms JSP1045.Prym.Near.hasBall_of_product
