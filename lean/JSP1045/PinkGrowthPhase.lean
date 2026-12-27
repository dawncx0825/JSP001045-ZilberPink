import JSP1045.PinkGrowthForms
import JSP1045.PinkPureSystems

/-! Projective evaluations in a moving frame change by unit-modulus
scalars when a lift of the point is changed. -/
noncomputable section
namespace JSP1045.PinkGrowth
open OAI.AlgebraicGeometry.ZilberPink Pink PurePeriod
open OAI.NumberTheory.Transcendence Analytic Matrix Set Filter Topology
open scoped Matrix.Norms.Operator
open JSP1045.PinkBridge
variable {s : PureDomain} {L : FlagLine s} {Γ : Subgroup s.G}

theorem spark_bound {k : s.G} (fix : k • s.o = s.o)
    {c : ℂ} (e : c • L.baseGenerator = spark L k) : ‖c‖ ≤ 1 := by
  have eq (n : ℕ) : spark L (k^n) = c^n • L.baseGenerator := by
    induction n with
    | zero => rw [pow_zero,pow_zero,one_smul,spark_one]
    | succ n ih =>
      rw [pow_succ',spark_mul,ih,map_smul,show travel L k L.baseGenerator = c • L.baseGenerator
        from e.symm,smul_smul,pow_succ]
  obtain ⟨C,b⟩ := s.bound_size_smul
  let R := s.radius s.o * (C * s.radius s.o)
  obtain ⟨M,h⟩ := ((s.compact R).image (spark_continuous L).norm).bddAbove
  have p := norm_pos_iff.mpr L.baseGenerator_ne
  by_contra! lt
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (M / ‖L.baseGenerator‖) lt
  have f (n : ℕ) : k ^ n • s.o = s.o := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',mul_smul,ih,fix]
  have q : s.size (k^n) ≤ R := by simpa only [f,R] using b (k^n) s.o
  have t : ‖spark L (k^n)‖ ≤ M := h ⟨_,⟨(s.norm_le_size _).trans q,
    (s.norm_le_size _).trans (by rw [s.size_inv]; exact q)⟩,rfl⟩
  rw [eq,norm_smul,norm_pow] at t
  exact ((div_lt_iff₀ p).mp hn).not_ge t

theorem spark_unit (L : FlagLine s) {g h : s.G} (e : g • s.o = h • s.o) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ c • spark L g = spark L h := by
  let k := g⁻¹ * h
  have fix : k • s.o = s.o := by rw [show k = g⁻¹ * h from rfl,mul_smul,← e,inv_smul_smul]
  have m : spark L k ∈ L.line s.o := fix ▸ spark_mem L k
  obtain ⟨c,t⟩ := L.line_mul L.baseGenerator_mem L.baseGenerator_ne m
  have f : k⁻¹ • s.o = s.o := inv_smul_eq_iff.mpr fix.symm
  obtain ⟨b,u⟩ := L.line_mul L.baseGenerator_mem L.baseGenerator_ne
    (show spark L k⁻¹ ∈ L.line s.o from f ▸ spark_mem L k⁻¹)
  have cb : c * b = 1 := by
    apply smul_left_injective ℂ L.baseGenerator_ne
    dsimp only
    rw [mul_smul,u,one_smul]
    change c • travel L k⁻¹ L.baseGenerator = _
    rw [← map_smul,t,← spark_mul,inv_mul_cancel,spark_one]
  have z := spark_bound fix t
  have z' := spark_bound f u
  refine ⟨c,le_antisymm z ?_,?_⟩
  · have n := congrArg norm cb
    rw [norm_mul,norm_one] at n
    exact n.ge.trans (mul_le_of_le_one_right (norm_nonneg _) z')
  · have eq : g * k = h := by simp [k]
    calc
      _ = travel L g (c • L.baseGenerator) := (map_smul (travel L g) c L.baseGenerator).symm
      _ = spark L (g*k) := by rw [t,spark_mul L g k]
      _ = _ := by rw [eq]

end JSP1045.PinkGrowth
#print axioms JSP1045.PinkGrowth.spark_unit
