import OAI.NumberTheory.Transcendence.Shared.TaylorSeries
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! A multivariate truncation in d variables has at most N^d coefficients.
Grouping the multilinear terms by their multiplicities avoids choosing
a symmetric representative of a power series. -/
noncomputable section
namespace JSP1045.PinkGrowth
open Set Filter Topology OAI.NumberTheory.Transcendence

variable {I A J : Type} [Fintype I] [DecidableEq I] [Fintype A] [Fintype J]

private def count {n : ℕ} (u : Fin n → I) (i : I) :=
  (Finset.univ.filter fun j => u j = i).card

private lemma count_sum {n : ℕ} (u : Fin n → I) : ∑ i, count u i = n := by
  have h := Finset.card_eq_sum_card_fiberwise (s := Finset.univ)
    (t := Finset.univ) (f := u) (fun _ _ => Finset.mem_univ _)
  exact h.symm.trans (by simp)

private def row (p : FormalMultilinearSeries ℂ (I → ℂ) ℂ) (n : ℕ) (m : I → ℕ) :=
  ∑ u : Fin n → I with count u = m, p n (fun j => Pi.single (u j) 1)

private def jet (p : FormalMultilinearSeries ℂ (I → ℂ) ℂ) {N : ℕ} (m : I → Fin N) :=
  row p (∑ i, (m i).val) (fun i => (m i).val)

private lemma diagonal (p : FormalMultilinearSeries ℂ (I → ℂ) ℂ)
    {n N : ℕ} (hn : n < N) (v : I → ℂ) :
    p n (fun _ => v) =
      ∑ m : I → Fin N, if (∑ i, (m i).val) = n then
        (∏ i, v i ^ (m i).val) * jet p m else 0 := by
  let idx (u : Fin n → I) (i : I) : Fin N := ⟨count u i,lt_of_le_of_lt
    (le_trans (Finset.card_filter_le ..) (by simp)) hn⟩
  let Z (u : Fin n → I) := p n (fun j => v (u j) • Pi.single (u j) 1)
  have e : p n (fun _ => v) = ∑ u, Z u := by
    have e0 : ∑ i, v i • (Pi.single i 1 : I → ℂ) = v := by
      ext i
      simp [Finset.sum_apply, Pi.single_apply]
    convert (p n).map_sum (fun _ i => v i • (Pi.single i 1 : I → ℂ)) using 2
    exact funext fun _ => e0.symm
  rw [e, ← Finset.sum_fiberwise _ idx]
  refine Finset.sum_congr rfl fun m _ => ?_
  split_ifs with h
  · unfold jet
    rw [h,row,Finset.mul_sum]
    have e' (u : Fin n → I) : idx u = m ↔ count u = fun i => (m i).val := by
      exact ⟨fun h => funext fun i => congrArg Fin.val (congrFun h i),
        fun h => funext fun i => Fin.ext (congrFun h i)⟩
    simp_rw [e']
    refine Finset.sum_congr rfl fun u hu => ?_
    have hu' := (Finset.mem_filter.mp hu).2
    have ep : ∏ j, v (u j) = ∏ i, v i ^ (m i).val := by
      rw [← Finset.prod_fiberwise' Finset.univ u v]
      exact Finset.prod_congr rfl fun i _ => by rw [Finset.prod_const, ← congrFun hu' i]; rfl
    unfold Z
    rw [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul, ep]
  · refine Finset.sum_eq_zero fun u hu => ?_
    have e' := (Finset.mem_filter.mp hu).2
    apply False.elim
    apply h
    rw [← e']
    exact count_sum u

theorem jet_dependence (N : ℕ) (p : J → A → FormalMultilinearSeries ℂ (I → ℂ) ℂ)
    (lt : Fintype.card A * N ^ Fintype.card I < Fintype.card J) :
    ∃ c : J → ℂ, (∃ j, c j ≠ 0) ∧ ∀ a n, n < N → ∀ v : I → ℂ,
      ∑ j, c j * p j a n (fun _ => v) = 0 := by
  let M (j : J) (u : A × (I → Fin N)) := jet (p j u.1) u.2
  have dep : ¬ LinearIndependent ℂ M := by
    intro h
    have b := h.fintype_card_le_finrank
    exact lt.not_ge (by simpa [Module.finrank_fintype_fun_eq_card,Fintype.card_fun] using b)
  obtain ⟨c,hc,ne⟩ := Fintype.not_linearIndependent_iff.mp dep
  refine ⟨c,ne,fun a n hn v => ?_⟩
  simp_rw [fun j => diagonal (p j a) hn v,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun m _ => ?_
  have z : ∑ j, c j * jet (p j a) m = 0 := by
    simpa [M,Finset.sum_apply] using congrFun hc (a,m)
  split_ifs
  · simp_rw [mul_left_comm (c _) (∏ i, v i ^ (m i).val)]
    rw [← Finset.mul_sum,z,mul_zero]
  · simp

end JSP1045.PinkGrowth
#print axioms JSP1045.PinkGrowth.jet_dependence
