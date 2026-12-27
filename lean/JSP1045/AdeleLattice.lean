import JSP1045.AdeleLatticeBasis
import OAI.NumberTheory.Transcendence.Groups.WeightedBasis

/-! Dyadic reduction of rational bases for full adelic lattices. The first
estimate of `GoN.basis` bounds rows, and its second bounds inverse columns. -/

noncomputable section
namespace JSP1045.Adelic
open Matrix Set Topology
open OAI.NumberTheory.Transcendence Modularity Groups Arith
open Module (Basis)

variable {n : Type} [Fintype n] [DecidableEq n]

private lemma coords (c : Basis n ℝ (n → ℝ)) (Q : GL n ℝ)
    (h : ∀ i j, Q.val i j = c i j) (i j : n) :
    Q⁻¹.val i j = c.repr (Pi.single i 1) j := by
  have co (x : n → ℝ) : (fun l => c.repr x l) ᵥ* Q.val = x := by
    funext k
    simpa [vecMul, dotProduct, h, -Basis.sum_repr] using congrFun (c.sum_repr x) k
  have H := congrArg (fun y => (y ᵥ* Q⁻¹.val) j) (co (Pi.single i 1))
  simp only [vecMul_vecMul, Units.mul_inv, vecMul_one, single_one_vecMul] at H
  exact H.symm

theorem reduce_real (a : GL n Af) :
    ∃ (q : GL n ℚ) (d : n → ℤ), GeneralLinearGroup.map (algebraMap ℚ Af) q * a ∈ glLevel n ∧
      let M := weightDiag d (Units.mk0 (2:ℝ) (by norm_num)) *
        GeneralLinearGroup.map (algebraMap ℚ ℝ) q
      ∀ i j, |M.val i j| ≤ 2 * gonError (Fintype.card n) ∧
        |M⁻¹.val i j| ≤ 2 * gonError (Fintype.card n) := by
  let e := Fintype.equivFin n
  obtain ⟨b,hb⟩ := GoN.basis (rows a) e
  obtain ⟨q,ha,hq⟩ := row_basis a b
  let Q := GeneralLinearGroup.map (algebraMap ℚ ℝ) q
  let c := b.ofZLatticeBasis ℝ (rows a)
  have hc (i j : n) : Q.val i j = c i j := by
    rw [show c i = (b i : n → ℝ) from Basis.ofZLatticeBasis_apply ..]
    exact hq i j
  have pos (i : n) : 0 < latticeMin (rows a) (e i) :=
    latticeMin_pos (rows a) (by
      rw [Module.finrank_fintype_fun_eq_card]
      exact (e i).isLt)
  choose k hk using fun i => exists_mem_Ico_zpow (pos i) (by norm_num : (1:ℝ) < 2)
  have hg := zero_le_one.trans (gonError_ge (Fintype.card n))
  refine ⟨q, fun i => - k i, ha, ?_⟩
  intro M i j
  dsimp only [M]
  constructor
  · rw [Units.val_mul, weightDiag_val, diagonal_mul, Units.val_zpow_eq_zpow_val,
        Units.val_mk0, abs_mul, abs_of_pos (by positivity), zpow_neg,
        inv_mul_le_iff₀ (by positivity)]
    change |(q.val i j : ℝ)| ≤ _
    rw [hq]
    have hi := (hk i).2
    rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), zpow_one] at hi
    calc
      _ ≤ ‖(b i : n → ℝ)‖ := norm_le_pi_norm _ _
      _ ≤ _ := (hb i).1
      _ ≤ _ := (mul_le_mul_of_nonneg_left hi.le hg).trans_eq (by ring)
  · rw [_root_.mul_inv_rev, Units.val_mul, ← map_inv (weightDiag _),
        weightDiag_val, mul_diagonal, Units.val_zpow_eq_zpow_val, Units.val_inv_eq_inv_val,
        Units.val_mk0, inv_zpow, zpow_neg, inv_inv, abs_mul,
        abs_of_pos (show 0 < (2:ℝ) ^ k j by positivity)]
    change |Q⁻¹.val i j| * _ ≤ _
    rw [coords c Q hc, mul_comm]
    refine (mul_le_mul_of_nonneg_right (hk j).1 (abs_nonneg _)).trans ?_
    have hj := (hb j).2 (Pi.single i 1)
    rw [Pi.norm_single, norm_one, mul_one] at hj
    exact hj.trans (by linarith)

/-- Every adelic frame admits a rational reduction with a uniformly compact
archimedean representative after diagonal scaling by integral powers of two. -/
theorem reduce (n : Type) [Fintype n] [DecidableEq n] :
    ∃ C : Set (GL n ℂ), IsCompact C ∧ ∀ a : GL n Af,
      ∃ (q : GL n ℚ) (d : n → ℤ), GeneralLinearGroup.map (algebraMap ℚ Af) q * a ∈ glLevel n ∧
        weightDiag d (Units.mk0 (2:ℂ) (by norm_num)) *
          GeneralLinearGroup.map (algebraMap ℚ ℂ) q ∈ C := by
  let B := 2 * gonError (Fintype.card n)
  let K := {M : Matrix n n ℝ | ∀ i j, |M i j| ≤ B}
  have hK : IsCompact K := by
    have hp : IsCompact {x : n → n → ℝ | ∀ i j, |x i j| ≤ B} :=
      isCompact_pi_infinite (fun _ : n => isCompact_pi_infinite (fun _ : n =>
        show IsCompact {a : ℝ | |a| ≤ B} by simp only [abs_le]; exact isCompact_Icc))
    exact hp
  let S : Set (GL n ℝ) := Units.embedProduct (Matrix n n ℝ) ⁻¹' (K ×ˢ (MulOpposite.op '' K))
  have hs : IsCompact S :=
    Units.isClosedEmbedding_embedProduct.isCompact_preimage
      (hK.prod (hK.image MulOpposite.continuous_op))
  let j : GL n ℝ →* GL n ℂ := GeneralLinearGroup.map (algebraMap ℝ ℂ)
  have hj : Continuous j := by
    apply Units.continuous_map
    exact continuous_matrix fun i k => Complex.continuous_ofReal.comp (continuous_apply_apply i k)
  refine ⟨j '' S,hs.image hj,fun a => ?_⟩
  obtain ⟨q,d,hq,h⟩ := reduce_real a
  let z := Units.mk0 (2 : ℝ) (by norm_num)
  let M := weightDiag d z * GeneralLinearGroup.map (algebraMap ℚ ℝ) q
  refine ⟨q,d,hq,M,⟨fun i l => (h i l).1, M⁻¹.val,fun i l => (h i l).2,rfl⟩,?_⟩
  have hz : Units.map (algebraMap ℝ ℂ).toMonoidHom z = Units.mk0 (2:ℂ) (by norm_num) := by
    apply Units.ext
    change algebraMap ℝ ℂ 2 = 2
    exact map_ofNat _ _
  dsimp only [j,M]
  rw [map_mul, map_weightDiag, hz, ← GeneralLinearGroup.map_comp_apply,
    ← GeneralLinearGroup.map_comp, ← IsScalarTower.algebraMap_eq]

end JSP1045.Adelic
#print axioms JSP1045.Adelic.reduce_real
#print axioms JSP1045.Adelic.reduce
