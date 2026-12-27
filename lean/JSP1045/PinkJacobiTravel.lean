import JSP1045.PinkGrowthRay

/-! Weighted continuation of a projective lift. The scalar multiplier
can depend on the path. Only its product with the chosen coordinates
has to be holomorphic. -/
noncomputable section
namespace JSP1045.Jacobi
open JSP1045.PinkGrowth
variable {X I J : Type} {u : X → I → ℂ} {w : X → ℝ} {p : ℂ → X} {B : ℝ}

structure Travel (u : X → I → ℂ) (w : X → ℝ) (p : ℂ → X) (B : ℝ) : Prop where
  pos : 0 ≤ B
  lift : ∃ a : ℂ → ℂ, a 1 = 1 ∧
    (∀ i, Slow (fun z => a z * u (p z) i)) ∧
    ∀ t : ℝ, ‖a (t * Complex.I)‖ * w (p 1) ≤ B * w (p (t * Complex.I))

namespace Travel

lemma of_const (u : X → I → ℂ) (w : X → ℝ) {x : X}
    (e : ∀ z, u (p z) = u x) (h : ∀ z, w (p z) = w x) : Travel u w p 1 := by
  refine ⟨zero_le_one,fun _ => 1,rfl,fun i => ?_,fun t => ?_⟩
  · simp only [e,one_mul]; exact Slow.const _
  · simp [h]

lemma comp {Y : Type} {f : Y → X} {r : ℂ → Y} (h : Travel u w (f ∘ r) B) :
    Travel (u ∘ f) (w ∘ f) r B := ⟨h.pos,h.lift⟩

lemma mono (h : Travel u w p B) {C : ℝ} (b : B ≤ C) (hw : ∀ x, 0 ≤ w x) :
    Travel u w p C := by
  obtain ⟨a,s,t,e⟩ := h.lift
  exact ⟨h.pos.trans b,a,s,t,fun x => (e x).trans (mul_le_mul_of_nonneg_right b (hw _))⟩

lemma normalized (h : Travel u w p B) (hw : ∀ x, 0 < w x) :
    ∃ r : ℂ → I → ℂ, r 1 = (w (p 1) : ℂ) • u (p 1) ∧
      (∀ i, Slow (fun z => r z i)) ∧
      ∀ t : ℝ, ∃ c : ℂ, ‖c‖ ≤ B ∧
        r (t * Complex.I) = c • ((w (p (t * Complex.I)) : ℂ) • u (p (t * Complex.I))) := by
  obtain ⟨a,s,t,e⟩ := h.lift
  refine ⟨fun z i => (w (p 1) : ℂ) * (a z * u (p z) i),by funext i; simp [s],
    fun i => (Slow.const _).mul (t i),fun r => ?_⟩
  let z := (r : ℂ) * Complex.I
  refine ⟨(w (p 1) : ℂ) * a z / w (p z),?_,?_⟩
  · rw [norm_div,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg (hw _).le,
      Real.norm_of_nonneg (hw _).le,div_le_iff₀ (hw _),mul_comm]
    exact e r
  · rw [smul_smul,div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hw _).ne')]
    funext i; exact (mul_assoc ..).symm

theorem prod {K : I → Type} [Fintype I] {v : ∀ i, X → K i → ℂ}
    {d : I → X → ℝ} {b : I → ℝ} (h : ∀ i, Travel (v i) (d i) p (b i))
    (hd : ∀ i x, 0 ≤ d i x) :
    Travel (fun x (j : ∀ i, K i) => ∏ i, v i x (j i)) (fun x => ∏ i, d i x) p (∏ i, b i) := by
  choose a o s e using fun i => (h i).lift
  refine ⟨Finset.prod_nonneg (fun i _ => (h i).pos),fun z => ∏ i, a i z,by simp [o],
    fun j => ?_,fun t => ?_⟩
  · simp only [← Finset.prod_mul_distrib]
    exact Slow.prod _ (fun i => s i (j i))
  · rw [norm_prod,← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun i _ => mul_nonneg (norm_nonneg _) (hd i _))
      (fun i _ => e i t)

end Travel
end JSP1045.Jacobi
#print axioms JSP1045.Jacobi.Travel.prod
#print axioms JSP1045.Jacobi.Travel.normalized
