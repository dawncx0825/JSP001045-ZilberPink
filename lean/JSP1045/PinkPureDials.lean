import JSP1045.PinkPureDialBase

/-! Integral periods and simultaneous rational dilations for the real action. -/
noncomputable section
namespace JSP1045.PinkBridge.PolarPlane
open OAI.AlgebraicGeometry.ZilberPink Pink PointedDomain PurePeriod
open OAI.NumberTheory.Transcendence Groups Matrix Set QGrp
open JSP1045.PinkGrowth
attribute [local instance 100] LieRing.ofAssociativeRing

variable {m : PointedDomain} {ι : Type} [Fintype ι] {n : ι → RealLie m.P}

theorem steps {β : Type} [Fintype β] (b : LieFrame m.P β) (K : m.Level)
    (H : RealLie m.P) (pos : ∀ i, ⁅H,n i⁆ = n i)
    (rat : ∀ i, ∃ t : ℕ, 0 < t ∧ (t:ℝ) • n i ∈ b.grid) :
    ∃ D : ℕ, 0 < D ∧ ∀ i, m.P.ex ((D:ℝ) • (n i).val) ∈ m.Gamma K := by
  have d (i) : ∃ d : ℕ, 0 < d ∧ m.P.ex (d • (n i).val) ∈ m.Gamma K := by
    obtain ⟨t,ht,hv⟩ := rat i
    rw [Nat.cast_smul_eq_nsmul] at hv
    obtain ⟨u,hu,hk,_⟩ := axis_period m b hv
      (show ⁅H,t • n i⁆ = t • n i from by rw [← Nat.cast_smul_eq_nsmul ℝ,lie_smul,pos]) K
    refine ⟨u*t,Nat.mul_pos hu ht,?_⟩
    rw [mul_smul]
    exact hk
  choose d hp hd using d
  refine ⟨∏ i, d i,Finset.prod_pos (fun i _ => hp i),fun i => ?_⟩
  rw [Nat.cast_smul_eq_nsmul]
  obtain ⟨k,e⟩ := Finset.dvd_prod_of_mem d (Finset.mem_univ i)
  rw [e,mul_comm,mul_smul,m.P.ex_nsmul]
  exact pow_mem (hd i) _

lemma dial_period (pair : ∀ i j, ⁅n i,n j⁆ = 0) (K : m.Level)
    (step : ∀ i, m.P.ex (n i).val ∈ m.Gamma K) (J : m.Level) :
    ∃ D : ℕ, 0 < D ∧ ∀ a : ι → ℤ, dial n ((D:ℝ) • fun i => (a i : ℝ)) ∈ m.deck J := by
  let U := (m.Gamma J).subgroupOf (m.Gamma K)
  have : U.FiniteIndex := ⟨(m.peak_arithmetic K).commensurable.vle.trans
    (m.peak_arithmetic J).commensurable.vle'⟩
  let D := U.normalCore.index
  have hd : D ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  have p (i) : m.P.ex (D • (n i).val) ∈ m.Gamma J := by
    rw [m.P.ex_nsmul]
    exact U.normalCore_le (U.normalCore.pow_index_mem (⟨_,step i⟩ : m.Gamma K))
  refine ⟨D,Nat.pos_of_ne_zero hd,fun a => ?_⟩
  let X (i) := ((a i : ℤ) • D • (n i).val)
  have v (i) : m.P.ex (X i) ∈ m.Gamma J := by
    unfold X
    cases a i with
    | ofNat t => rw [Int.ofNat_eq_natCast,natCast_zsmul,m.P.ex_nsmul]; exact pow_mem (p i) t
    | negSucc t =>
      rw [Int.negSucc_eq,neg_smul,← Nat.cast_succ,natCast_zsmul,m.P.ex_neg,m.P.ex_nsmul]
      exact inv_mem (pow_mem (p i) _)
  have c (i j) : ⁅X i,X j⁆ = 0 := by
    have a' : ⁅(n i).val,(n j).val⁆ = 0 := congrArg Subtype.val (pair i j)
    simp only [X,← Nat.cast_smul_eq_nsmul ℂ,← Int.cast_smul_eq_zsmul ℂ,smul_lie,
      lie_smul,a',smul_zero]
  have e : (dial n ((D:ℝ) • fun i => (a i : ℝ))).val = m.P.ex (∑ i, X i) := by
    change τ n _ = _
    unfold τ
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [X,Function.comp_apply,Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,
      Complex.ofReal_natCast,Complex.ofReal_intCast,← Nat.cast_smul_eq_nsmul ℂ,
      ← Int.cast_smul_eq_zsmul ℂ,smul_smul,mul_comm]
  change (dial n _).val ∈ m.Gamma J
  rw [e]
  suffices ∀ s : Finset ι, m.P.ex (∑ i ∈ s, X i) ∈ m.Gamma J from this Finset.univ
  classical
  intro s
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    have q : ⁅X i, ∑ j ∈ s, X j⁆ = 0 := by simp only [lie_sum,c,Finset.sum_const_zero]
    rw [Finset.sum_insert hi,m.P.ex_add _ _ (sub_eq_zero.mp (congrArg Subtype.val q))]
    exact mul_mem (v i) ih

theorem dials [DecidableEq ι] (p : m.Prime) (K : m.Level) (pair : ∀ i j, ⁅n i,n j⁆ = 0)
    (H : RealLie m.P) (pos : ∀ i, ⁅H,n i⁆ = n i)
    (step : ∀ i, m.P.ex (n i).val ∈ m.Gamma K) (ne : ∀ i, n i ≠ 0) :
    ∃ d : (ι → ℝ) → m.moves, (∀ a, (d a).val = τ n (Complex.ofReal ∘ a)) ∧
      (∀ a : ι → ℚ, d (fun i => a i) ∈ m.rats) ∧
      (∀ A : ℝ, ∃ (δ : m.moves) (r : ℝ), δ ∈ m.rats ∧ A < r ∧
        ∀ a, δ * d a * δ⁻¹ = d (r • a)) ∧
      (∀ i, d (Pi.single i 1) ∈ m.deck K ∧ d (Pi.single i 1) ≠ 1) ∧
      (∀ J : m.Level, ∃ D : ℕ, 0 < D ∧
        ∀ a : ι → ℤ, d ((D:ℝ) • (fun i => (a i : ℝ))) ∈ m.deck J) := by
  have v (i) := axis_gal (pos i) (step i)
  refine ⟨dial n,fun _ => rfl,dial_rat H pos v,dial_enlarge p H pos v ne,
    fun i => ⟨?_,?_⟩,dial_period pair K step⟩
  · change (dial n _).val ∈ m.Gamma K
    rw [dial_one]
    exact step i
  · intro e
    apply axis_ne_one (pos i) (ne i)
    rw [← dial_one n i,e]
    rfl

end JSP1045.PinkBridge.PolarPlane
#print axioms JSP1045.PinkBridge.PolarPlane.steps
#print axioms JSP1045.PinkBridge.PolarPlane.dials
