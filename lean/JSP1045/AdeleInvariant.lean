import OAI.AlgebraicGeometry.ZilberPink.Pink
import OAI.NumberTheory.Transcendence.Groups.Arith.Levels
import OAI.NumberTheory.Transcendence.Groups.ClassNumber.OrbitCoordinates

/-! Rational invariant values on adelically reduced frames. -/
noncomputable section
namespace JSP1045.Adelic
open Set Matrix OAI.AlgebraicGeometry.ZilberPink.Pink
open OAI.NumberTheory.Transcendence Groups ClassNumber Modularity
open MvPolynomial (aeval)

variable {n : Type} [DecidableEq n] [Fintype n]

lemma polynomial_denominator {ι : Type} (p : MvPolynomial ι ℚ) :
    ∃ d : ℕ, 0 < d ∧ ∀ x : ι → Af, (∀ i, x i ∈ Af.O) →
      (d : Af) * aeval x p ∈ Af.O := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨c.den, c.den_pos, fun x hx => ?_⟩
    rw [MvPolynomial.aeval_C]
    change _ * Af.rat c ∈ _
    rw [← map_natCast Af.rat, ← map_mul, mul_comm, Rat.mul_den_eq_num, map_intCast]
    exact intCast_mem _ _
  | add p r hp hr =>
    obtain ⟨d,hd,hp⟩ := hp
    obtain ⟨e,he,hr⟩ := hr
    refine ⟨d*e, Nat.mul_pos hd he, fun x hx => ?_⟩
    rw [map_add, Nat.cast_mul, mul_comm (d : Af) e, mul_add, mul_assoc, mul_comm (e : Af) d, mul_assoc]
    exact add_mem (mul_mem (natCast_mem _ _) (hp x hx)) (mul_mem (natCast_mem _ _) (hr x hx))
  | mul_X p i hp =>
    obtain ⟨d,hd,hp⟩ := hp
    refine ⟨d,hd,fun x hx => ?_⟩
    rw [map_mul, MvPolynomial.aeval_X, ← mul_assoc]
    exact mul_mem (hp x hx) (hx i)

lemma rat_poly_map {A : Type} [CommRing A] [Algebra ℚ A] (q : GL n ℚ)
    (p : MvPolynomial (Bool × n × n) ℚ) :
    aeval (glEntries (GeneralLinearGroup.map (algebraMap ℚ A) q)) p =
      algebraMap ℚ A (aeval (glEntries q) p) :=
  aeval_glEntries_map (Algebra.ofId ℚ A) q p

lemma eval_left_map {A B : Type} [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B]
    (g : A →ₐ[ℚ] B) (q : GL n ℚ) (x : GL n A)
    (p : MvPolynomial (Bool × n × n) ℚ) :
    g (aeval (glEntries (GeneralLinearGroup.map (algebraMap ℚ A) q * x)) p) =
      aeval (glEntries (GeneralLinearGroup.map (algebraMap ℚ B) q *
        GeneralLinearGroup.map g.toRingHom x)) p := by
  rw [← aeval_glEntries_map, map_mul, ← MonoidHom.comp_apply,
    ← GeneralLinearGroup.map_comp, show g.toRingHom.comp (algebraMap ℚ A) =
      algebraMap ℚ B from RingHom.ext g.commutes]

variable {G : QGrp}

lemma invariant_eval (p : MvPolynomial (Bool × G.n × G.n) ℚ)
    (h : ∀ (x : GL G.n ℂ) (z : G),
      aeval (glEntries (x * z.val)) p = aeval (glEntries x) p)
    (q : GL G.n ℚ) (a : G.af) :
    aeval (glEntries (GeneralLinearGroup.map Af.rat q * a.val)) p =
      Af.rat (aeval (glEntries q) p) := by
  obtain ⟨A,_,_,x,f,g,hx,hz,ext⟩ := modelPoints.exists_cover
    (⟨a.val,a.property⟩ : modelPoints ℚ (G.sub : Set (GL G.n ℂ)) Af)
  have e : aeval (glEntries (GeneralLinearGroup.map (algebraMap ℚ A) q * x.val)) p =
      algebraMap ℚ A (aeval (glEntries q) p) := by
    apply ext
    intro z
    rw [eval_left_map, ← modelPoints.post_val, hz, modelPoints.of_val, h, rat_poly_map,
      AlgHom.commutes]
  have e' := congrArg f e
  rw [eval_left_map, ← modelPoints.post_val, hx, AlgHom.commutes] at e'
  exact e'

variable {w : Weight G.n} {f : GL G.n ℂ → ℂ}

theorem invariant_denominator (hf : IsHomogeneousInvariant G.sub w f) :
    ∃ d : ℕ, 0 < d ∧ ∀ (q : GL G.n ℚ) (a : G.af),
      GeneralLinearGroup.map Af.rat q * a.val ∈ glLevel G.n →
      ∃ z : ℤ, (d : ℂ) * f (GeneralLinearGroup.map (algebraMap ℚ ℂ) q) = z := by
  obtain ⟨p,hp⟩ := (regular_equivariantOver_GL_iff (K := ℚ)).mp
    ⟨hf.regular, fun σ _ => hf.twist_eval σ⟩
  obtain ⟨d,hd,h⟩ := polynomial_denominator p
  refine ⟨d,hd,fun q a ha => ?_⟩
  have H := h _ (mem_glLevel.mp ha)
  rw [invariant_eval p (G := G) (fun x z => by rw [hp, hp, hf.right]),
    ← map_natCast Af.rat, ← map_mul, Af.rat_mem_O] at H
  obtain ⟨z,hz⟩ := H
  refine ⟨z,?_⟩
  rw [← hp, rat_poly_map, ← map_natCast (algebraMap ℚ ℂ), ← map_mul,
    ← hz, map_intCast]

theorem invariant_finite (hf : IsHomogeneousInvariant G.sub w f) (R : ℝ) :
    ∃ S : Set ℂ, S.Finite ∧ ∀ (q : GL G.n ℚ) (a : G.af),
      GeneralLinearGroup.map Af.rat q * a.val ∈ glLevel G.n →
      ‖f (GeneralLinearGroup.map (algebraMap ℚ ℂ) q)‖ ≤ R →
      f (GeneralLinearGroup.map (algebraMap ℚ ℂ) q) ∈ S := by
  obtain ⟨d,hd,H⟩ := invariant_denominator hf
  obtain ⟨N,hN⟩ := exists_nat_gt ((d : ℝ) * R)
  refine ⟨_, (Set.finite_Icc (-(N : ℤ)) (N : ℤ)).image (fun z : ℤ => (z : ℂ) / (d : ℂ)),
    fun q a ha hq => ?_⟩
  obtain ⟨z,hz⟩ := H q a ha
  refine ⟨z,?_,(div_eq_iff (by exact_mod_cast hd.ne' : (d : ℂ) ≠ 0)).mpr
    (hz.symm.trans (mul_comm ..))⟩
  have e : |(z : ℝ)| ≤ (N : ℝ) := by
    rw [← Complex.norm_intCast, ← hz, norm_mul, Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg d)).trans hN.le
  rw [Set.mem_Icc, ← abs_le]
  exact_mod_cast e

end JSP1045.Adelic
#print axioms JSP1045.Adelic.invariant_denominator
#print axioms JSP1045.Adelic.invariant_finite
