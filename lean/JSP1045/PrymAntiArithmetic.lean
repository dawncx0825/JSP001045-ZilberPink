import JSP1045.PrymRayRational
import JSP1045.PrymPureIntegral

/-! Integral dyadic monodromy of a kernel over the entire star.
The choice of Betti coordinates is saturated and does not require
a de Rham basis on this chart. -/
noncomputable section
set_option maxHeartbeats 400000
namespace JSP1045.Prym
open Matrix Function OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems
local notation "K" => ℚ_[2]
local notation "ρ" => algebraMap ℚ K
local notation "ζ" => algebraMap ℤ ℚ
local notation "Loops" => Path.Homotopic.Quotient

variable {H : Hall} {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (X : ArithmeticSystem 2 H m)

def SubTransport (Y : ArithmeticSystem 2 H n) (B : Matrix m n ℚ) : Prop :=
  ∀ s t r, (X.tr s t r).val * B.map ρ = B.map ρ * (Y.tr s t r).val

lemma SubTransport.arch {X : ArithmeticSystem 2 H m} {Y : ArithmeticSystem 2 H n}
    {B : Matrix m n ℚ} (h : SubTransport X Y B) (s t : H.Mark) (q : Loops (H.loc s) (H.loc t)) :
    (X.betti s t q).val * B = B * (Y.betti s t q).val := by
  have b := h s t (H.sail q)
  rw [← X.map_betti,← Y.map_betti] at b
  apply Matrix.map_injective (algebraMap ℚ K).injective
  simp only [Matrix.map_mul]
  exact b

private lemma integral_restriction {Y : ArithmeticSystem 2 H n}
    {i : Matrix m n ℤ} {l : Matrix n m ℤ} (li : l * i = 1)
    (h : SubTransport X Y (i.map ζ)) (a : X.Integral) (b : X.BettiIntegral) :
    Y.Integral ∧ Y.BettiIntegral := by
  constructor
  · intro s t r
    obtain ⟨g,hg⟩ := a s t r
    let ι := algebraMap ℤ ℤ_[2]
    let σ := algebraMap ℤ_[2] K
    have hli : l.map ι * i.map ι = 1 := by rw [← Matrix.map_mul,li]; simp
    refine Pure.units_restrict σ (IsFractionRing.injective ..) hli (A := g) ?_
    have w := h s t r
    have q : (i.map ζ).map ρ = (i.map ι).map σ := by
      exact congrArg (fun u : ℤ →+* K => i.map u) (Subsingleton.elim ((algebraMap ℚ K).comp ζ) (σ.comp ι))
    rw [q,← hg] at w
    exact w
  · intro s t e
    obtain ⟨g,hg⟩ := b s t e
    refine Pure.units_restrict ζ (IsFractionRing.injective ..) li (A := g) ?_
    have w := h s t (H.dock e)
    rw [X.tr_dock,Y.tr_dock,← hg] at w
    apply Matrix.map_injective (algebraMap ℚ K).injective
    simp only [Matrix.map_mul]
    exact w

theorem arithmetic_kernel (N : Matrix m m ℚ) (a : X.Integral) (b : X.BettiIntegral)
    (comm : ∀ r : H.Anchor, N.map ρ * (X.onAnchor r).val = (X.onAnchor r).val * N.map ρ) :
    ∃ (n : ℕ) (Y : ArithmeticSystem 2 H (Fin n)) (B : Matrix m (Fin n) ℚ),
      Injective B.mulVec ∧ B.mulVecLin.range = N.mulVecLin.ker ∧
      SubTransport X Y B ∧ Y.Integral ∧ Y.BettiIntegral := by
  obtain ⟨n,i,l,li,e⟩ := Pure.rational_kernel N
  let B := i.map ζ
  have inj : Injective B.mulVec :=
    minj_of_leftInverse (C := l.map ζ) (by unfold B; rw [← Matrix.map_mul,li]; simp)
  have h : Function.Exact (B.map ρ).mulVec (N.map ρ).mulVec :=
    Ray.exact_over (mat_exact_iff.mpr e.symm)
  have stable (r : H.Anchor) (v) :
      (X.onAnchor r).val *ᵥ B.map ρ *ᵥ v ∈ Set.range (B.map ρ).mulVec := by
    apply (h _).mp
    rw [mulVec_mulVec,comm,← mulVec_mulVec,(h (B.map ρ *ᵥ v)).mpr ⟨v,rfl⟩,mulVec_zero]
  obtain ⟨R,c,hr⟩ := subaction X.onAnchor (X.continuous_tr H.zero H.zero) (B.map ρ)
    ((B.injective_mulVec_map_iff _).mpr inj) stable
  have geom (q : Loops (H.loc H.zero) (H.loc H.zero)) :
      ∃ M : GL (Fin n) ℚ, GeneralLinearGroup.map ρ M = R (H.sail q) := by
    have eq : l.map ζ * B = 1 := by unfold B;rw [← Matrix.map_mul,li];simp
    refine Pure.units_restrict ρ (algebraMap ℚ K).injective eq (A := X.betti H.zero H.zero q) ?_
    have w := (hr (H.sail q)).symm
    change (X.tr H.zero H.zero (H.sail q)).val * B.map ρ = _ at w
    rw [← X.map_betti] at w
    exact w
  choose M hm using geom
  obtain ⟨Y,⟨hy,_⟩,_⟩ := ArithmeticSystem.of_monodromy R M c (fun q => (hm q).symm)
  have tr : SubTransport X Y B := by
    intro s t r
    rw [← X.onAnchor_moor,← Y.onAnchor_moor,hy]
    exact (hr _).symm
  exact ⟨n,Y,B,inj,e,tr,integral_restriction X li tr a b⟩

end JSP1045.Prym
#print axioms JSP1045.Prym.arithmetic_kernel
