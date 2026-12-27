import JSP1045.PrymDivFactorExists
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CyclotomicConjugation

/-! The rank-two coinvariant row is stable under arithmetic comparison.
A scalar twist realizes the prescribed Tate transport on that row. -/
noncomputable section
namespace JSP1045.Prym
open Matrix Filter Topology OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CyclotomicConjugation
open scoped Matrix.Norms.Elementwise
local notation "K" => ℚ_[2]
local notation "Row" => Matrix Unit (Fin 2) K
local notation "Loops" => Path.Homotopic.Quotient

namespace Factor

lemma proportional {M : Matrix (Fin 2) (Fin 2) K} (hm : M ≠ 1) {u v : Row}
    (nz : v ≠ 0) (a : u * M = u) (b : v * M = v) : ∃ c : K, u = c • v := by
  let N := M - 1
  have hu : u * N = 0 := by rw [show N = M-1 from rfl,Matrix.mul_sub,a,Matrix.mul_one,sub_self]
  have hv : v * N = 0 := by rw [show N = M-1 from rfl,Matrix.mul_sub,b,Matrix.mul_one,sub_self]
  obtain ⟨i,j,hij⟩ : ∃ i j, N i j ≠ 0 := by
    by_contra! h
    exact hm (sub_eq_zero.mp (Matrix.ext h : N = 0))
  have x := congrArg (fun A : Row => A () j) hu
  have y := congrArg (fun A : Row => A () j) hv
  simp only [Matrix.mul_apply,Fin.sum_univ_two,Matrix.zero_apply] at x y
  have minor : u () 0 * v () 1 = v () 0 * u () 1 := by
    revert hij
    revert i
    rw [Fin.forall_fin_two]
    constructor <;> intro h <;> apply mul_right_cancel₀ h
    · linear_combination v () 1 * x - u () 1 * y
    · linear_combination u () 0 * y - v () 0 * x
  obtain ⟨k,hk⟩ : ∃ k, v () k ≠ 0 := by
    by_contra! h
    exact nz (Matrix.ext fun _ j => h j)
  refine ⟨u () k / v () k,?_⟩
  ext t l
  cases t
  rw [Matrix.smul_apply,smul_eq_mul,div_mul_eq_mul_div,eq_div_iff hk]
  clear hk
  revert k l
  simp only [Fin.forall_fin_two]
  exact ⟨⟨trivial,(minor.trans (mul_comm _ _)).symm⟩,minor.trans (mul_comm _ _),trivial⟩

lemma fixed {M T : Matrix (Fin 2) (Fin 2) K} {c : K} (sc : Scale c T M M)
    (u : Row) (hu : u * M = u) : u * T * M = u * T := by
  obtain ⟨k,_,ht⟩ := sc
  have hp (i : ℕ) : u * M^i = u := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ,← Matrix.mul_assoc,ih,hu]
  have hc : Continuous (fun A : Matrix (Fin 2) (Fin 2) K => u * A) :=
    continuous_const.matrix_mul continuous_id
  rw [Matrix.mul_assoc]
  refine tendsto_nhds_unique ((hc.tendsto _).comp ht) ?_
  refine tendsto_const_nhds.congr fun i => ?_
  simp only [Function.comp_apply,← Matrix.mul_assoc,hp]

end Factor

theorem factor_row {H : Hall} (X : ArithmeticSystem 2 H Unit)
    (Y : ArithmeticSystem 2 H (Fin 2)) (s : H.Mark) (β : Row) (nz : β ≠ 0)
    (geom : ∀ q : Loops (H.loc s) (H.loc s),
      (X.tr s s (H.sail q)).val * β = β * (Y.tr s s (H.sail q)).val)
    (M : Matrix (Fin 2) (Fin 2) K) (hm : M ≠ 1) (hb : β * M = β)
    (sc : ∀ r, ∃ c, Scale c (Y.tr s s r).val M M) :
    ∃ D : Factor H, ∀ u v r, (X.tr u v r).val * β = β * ((D.system Y).tr u v r).val := by
  suffices ∀ r, ∃ c : K, (X.tr s s r).val * β = c • (β * (Y.tr s s r).val) by
    obtain ⟨D,e⟩ := factor_match X Y s β nz geom this
    exact ⟨D,factor_bases X _ s β e⟩
  intro r
  obtain ⟨c,hc⟩ := sc r
  apply Factor.proportional hm
  · intro h
    apply nz
    simpa only [Matrix.mul_assoc,Units.mul_inv,Matrix.mul_one,Matrix.zero_mul] using
      congrArg (fun A : Row => A * (Y.tr s s r)⁻¹.val) h
  · rw [Matrix.mul_assoc,hb]
  · exact Factor.fixed hc _ hb

end JSP1045.Prym
#print axioms JSP1045.Prym.factor_row
