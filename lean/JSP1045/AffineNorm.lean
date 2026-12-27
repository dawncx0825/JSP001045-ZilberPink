module
public import JSP1045.AffineLine
public import Mathlib.RingTheory.NoetherNormalization

/-! Inverse bounds for nonzero functions via the orbit product in
a finite cover of affine space. -/
@[expose] public noncomputable section
namespace JSP1045.AffineUnit
open _root_.Topology Filter Set Function Polynomial
open OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.ZilberPink.Coefficients

variable {k B : Type} [Field k] [CommRing B] [Algebra k B] {σ : k →+* ℂ}

section Lines
variable {ι : Type}

open MvPolynomial in
lemma segment (x y : Sol σ (MvPolynomial ι k)) :
    ∃ (l : (MvPolynomial ι k) →+* Polynomial ℂ) (p : ℂ → Sol σ (MvPolynomial ι k)),
      (∀ z a, p z a = (l a).eval z) ∧ p 0 = x ∧ p 1 = y := by
  let v (i : ι) := Polynomial.C (x (MvPolynomial.X i)) +
    Polynomial.X * Polynomial.C (y (MvPolynomial.X i) - x (MvPolynomial.X i))
  let l := eval₂Hom (Polynomial.C.comp σ) v
  let p : ℂ → Sol σ (MvPolynomial ι k) := fun z => ⟨(evalRingHom z).comp l, by
    intro a
    change Polynomial.eval z (eval₂Hom (Polynomial.C.comp σ) v (MvPolynomial.C a)) = _
    rw [eval₂Hom_C,RingHom.comp_apply,Polynomial.eval_C]⟩
  refine ⟨l,p,fun _ _ => rfl,?_,?_⟩
  · apply Sol.ext
    suffices h : (p 0).toRingHom = x.toRingHom from fun a => congrArg (fun f : MvPolynomial ι k →+* ℂ => f a) h
    ext i
    · exact ((p 0).commutes i).trans (x.commutes i).symm
    change Polynomial.eval 0 (eval₂Hom (Polynomial.C.comp σ) v (MvPolynomial.X i)) = _
    simp [v]
  · apply Sol.ext
    suffices h : (p 1).toRingHom = y.toRingHom from fun a => congrArg (fun f : MvPolynomial ι k →+* ℂ => f a) h
    ext i
    · exact ((p 1).commutes i).trans (y.commutes i).symm
    change Polynomial.eval 1 (eval₂Hom (Polynomial.C.comp σ) v (MvPolynomial.X i)) = _
    simp [v]

variable [Finite ι] [Algebra (MvPolynomial ι k) B] [IsScalarTower k (MvPolynomial ι k) B] [Algebra.IsIntegral (MvPolynomial ι k) B]
    [IsDomain B] [Finite (B ≃ₐ[(MvPolynomial ι k)] B)] [Algebra.IsInvariant (MvPolynomial ι k) B (B ≃ₐ[(MvPolynomial ι k)] B)]

lemma norm_const (hq : IsQuotientMap (res (MvPolynomial ι k) (σ := σ) (B := B)))
    {N : Sol σ (MvPolynomial ι k) → ℂ} (c : Continuous N) (nz : ∀ x, N x ≠ 0)
    (hol : AlongArcs (N ∘ res (MvPolynomial ι k) (B := B))) (bound : Controlled (N ∘ res (MvPolynomial ι k) (B := B))) :
    ∃ a : ℂ, ∀ y, N y = a := by
  obtain ⟨r,hr,hs⟩ := discriminant (σ := σ) (R := (MvPolynomial ι k)) (B := B)
  have : Nonempty (Sol σ (MvPolynomial ι k)) := ⟨⟨MvPolynomial.eval₂Hom σ (fun _ => 0),
    fun _ => MvPolynomial.eval₂Hom_C ..⟩⟩
  obtain ⟨x,hx⟩ := (Sol.dense_nonvanishing σ hr).nonempty
  refine ⟨N x,fun y => ?_⟩
  obtain ⟨l,p,e,rfl,rfl⟩ := segment x y
  exact (through hq c nz hol bound hs l p e hx).symm
end Lines

section Orbit
variable {R : Type} [CommRing R] [Algebra k R] [Algebra R B] [IsScalarTower k R B]
    [Fintype (B ≃ₐ[R] B)]

local notation "G" => B ≃ₐ[R] B

def prodOver (R : Type) [CommRing R] [Algebra k R] [Algebra R B] [IsScalarTower k R B] [Fintype (B ≃ₐ[R] B)]
    (F : Sol σ B → ℂ) (x : Sol σ B) := ∏ g : B ≃ₐ[R] B, F (twist g x)

variable {F : Sol σ B → ℂ}

lemma prod_cont (hc : Continuous F) : Continuous (prodOver R F) :=
  continuous_finsetProd _ fun g _ => hc.comp (twist_continuous g)

lemma prod_nz (h : ∀ x, F x ≠ 0) (x) : prodOver R F x ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ => h _

lemma prod_arcs (h : AlongArcs F) : AlongArcs (prodOver R F) := by
  intro x z cx hx
  apply DifferentiableAt.fun_finsetProd (u := Finset.univ) (f := fun g : G => F ∘ twist g ∘ x)
  exact fun g _ => h (twist g ∘ x) z ((twist_continuous g).continuousAt.comp cx)
    (fun a => hx (g a))

lemma prod_bound (h : Controlled F) : Controlled (prodOver R F) :=
  fun b x hx => Growth.prod fun g _ => h b (twist g ∘ x) (fun a => hx (g a))

variable [Algebra.IsInvariant R B (B ≃ₐ[R] B)]

lemma norm_descend (hq : IsQuotientMap (res R (σ := σ) (B := B))) (hc : Continuous F) :
    ∃ N : Sol σ R → ℂ, Continuous N ∧ N ∘ res R = prodOver R F := by
  choose j hj using hq.surjective
  have e : (prodOver R F ∘ j) ∘ res R = prodOver R F := by
    funext x
    obtain ⟨g,hg⟩ := orbit (hj (res R x)).symm
    change prodOver R F (j (res R x)) = _
    rw [← hg]
    exact Fintype.prod_equiv (Equiv.mulLeft g) _ _ (fun _ => rfl)
  exact ⟨_, hq.continuous_iff.mpr (e.symm ▸ prod_cont hc),e⟩

omit [Algebra.IsInvariant R B (B ≃ₐ[R] B)] in
lemma inv_of_prod (nz : ∀ x, F x ≠ 0) (bound : Controlled F)
    {a : ℂ} (he : ∀ x, prodOver R F x = a) : Controlled (fun x => (F x)⁻¹) := by
  classical
  intro T b x hx
  have h := Growth.prod (s := Finset.univ.erase (1 : G))
    (fun g _ => bound b (twist g ∘ x) (fun v => hx (g v)))
  refine (h.mul (Growth.const a⁻¹)).congr fun t => ?_
  let f := fun g : G => F (twist g (x t))
  have p : f 1 * ∏ g ∈ Finset.univ.erase (1 : G), f g = a :=
    (Finset.mul_prod_erase _ f (Finset.mem_univ _)).trans (he (x t))
  have hne : a ≠ 0 := (he (x t)) ▸ prod_nz (R := R) nz (x t)
  change (∏ g ∈ Finset.univ.erase (1 : G), f g) * a⁻¹ = (f 1)⁻¹
  apply eq_inv_of_mul_eq_one_right
  rw [← mul_assoc,p,mul_inv_cancel₀ hne]

end Orbit
end JSP1045.AffineUnit
#print axioms JSP1045.AffineUnit.inv_of_prod
#print axioms JSP1045.AffineUnit.norm_const
