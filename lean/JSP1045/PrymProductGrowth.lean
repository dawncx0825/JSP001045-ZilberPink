import JSP1045.PrymGrowth
import JSP1045.PrymTensorFrame

/-! Product growth in the elementwise norm used by the induction criterion. -/
noncomputable section
set_option maxHeartbeats 175000
namespace JSP1045.Prym
open Matrix Filter Asymptotics
open OAI.NumberTheory.Transcendence OAI.AlgebraicGeometry.ZilberPink
open scoped Matrix.Norms.Elementwise Kronecker
variable {n m α : Type} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    {l : Filter α} {z : α → ℂ}

omit [DecidableEq n] [DecidableEq m] in
lemma kron_growth {a b : ℕ} {A : α → Matrix n n ℂ} {B : α → Matrix m m ℂ}
    (ha : A =O[l] (fun i => (1 + ‖z i‖)^a))
    (hb : B =O[l] (fun i => (1 + ‖z i‖)^b)) (c : ℂ) :
    (fun i => c • (A i ⊗ₖ B i)) =O[l] (fun i => (1 + ‖z i‖)^(a+b)) := by
  have h : (fun i => A i ⊗ₖ B i) =O[l] (fun i => ‖A i‖ * ‖B i‖) := by
    apply IsBigO.of_norm_le
    intro i
    apply (Matrix.norm_le_iff (by positivity)).mpr
    intro j k
    rw [kroneckerMap_apply,norm_mul]
    exact mul_le_mul (norm_entry_le_entrywise_sup_norm (A i))
      (norm_entry_le_entrywise_sup_norm (B i)) (norm_nonneg _) (norm_nonneg _)
  exact ((h.trans (ha.norm_left.mul hb.norm_left)).congr_right
    (fun i => (pow_add (1 + ‖z i‖) a b).symm)).const_smul_left c

theorem Regular.product {A : α → GL n ℂ} {B : α → GL m ℂ} {C : α → GL (n × m) ℂ}
    (ha : Regular A z l) (hb : Regular B z l)
    (h : ∀ i, (C i).val = tatePeriod⁻¹ • ((A i).val ⊗ₖ (B i).val)) :
    ∃ k : ℕ, (fun i => (C i).val) =O[l] (fun i => (1 + ‖z i‖)^k) ∧
      (fun i => (C i)⁻¹.val) =O[l] (fun i => (1 + ‖z i‖)^k) := by
  obtain ⟨a,x,y⟩ := ha.mild
  obtain ⟨b,u,v⟩ := hb.mild
  refine ⟨a+b,(kron_growth x u _).congr_left (fun i => (h i).symm),
    (kron_growth y v tatePeriod).congr_left ?_⟩
  intro i
  apply (C i).mul_right_inj.mp
  rw [Units.mul_inv,h,Matrix.mul_smul,Matrix.smul_mul,← mul_kronecker_mul,
    Units.mul_inv,Units.mul_inv,one_kronecker_one,smul_inv_smul₀ tatePeriod_ne_zero]

end JSP1045.Prym
#print axioms JSP1045.Prym.Regular.product
