/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math (OpenAI and contributors).
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/
  OAI/NumberTheory/Transcendence/MumfordTate/A/DegreeBound.lean
  OAI/NumberTheory/Transcendence/PeriodRelations/Reconstruction/Chevalley.lean
  OAI/NumberTheory/Transcendence/IteratedPeriods/UniformDefiningTensors.lean
  OAI/NumberTheory/Transcendence/GeometricPeriods/HodgeVariation/UniformGenerators.lean
Changes for JSP1045. Ordinary imports and separate Direct namespaces.
Single Hodge cocharacter only. Local copies of the private degree lemmas
avoid importing private declarations. No arithmetic comparison is used.
-/

import OAI.NumberTheory.Transcendence.Groups.Group.Word
import OAI.NumberTheory.Transcendence.Groups.Group.Equations
import OAI.NumberTheory.Transcendence.Groups.Group.Rational
import OAI.NumberTheory.Transcendence.Groups.Affine.Fiber
import OAI.NumberTheory.Transcendence.Shared.EffectiveNull.Elimination
import OAI.NumberTheory.Transcendence.Groups.RSys.LineChevalley
import OAI.NumberTheory.Transcendence.Groups.Hodge.Generate
import OAI.NumberTheory.Transcendence.Groups.Hodge.Growth
import OAI.NumberTheory.Transcendence.Groups.Hodge.Action
import OAI.NumberTheory.Transcendence.MumfordTate.A.DegreeBound
import OAI.NumberTheory.Transcendence.GeometricPeriods.HodgeVariation.Equations

noncomputable section
namespace OAI.NumberTheory.Transcendence.GeometricPeriods.Direct.Yard

open OAI.NumberTheory.Transcendence Groups Matrix Set A3 EffectiveNull
open Fintype (card)
open scoped Pointwise

variable {n : Type} [DecidableEq n] [Fintype n] {G : Subgroup (GL n ℂ)}

private lemma regular_weightedBasisHom (w : n → ℤ) (b : GL n ℂ) :
    Regular (weightedBasisHom w b) := by
  have h : Regular (fun x : ℂˣ => (weightDiag w x).val) := by
    refine regular_matrix fun i j => ?_
    simp_rw [weightDiag_val, diagonal_apply]
    split_ifs
    · exact (regular_id'.zpow _).units_val
    · exact regular_const
  have h' : Regular (weightDiag w (R := ℂ)) :=
    regular_units_iff.mpr ⟨h, (h.comp regular_id'.inv).congr (by simp)⟩
  exact (regular_const.mul h').mul regular_const

open EffectiveNull

section

variable {X ι : Type} {c : X → ι → ℂ} {d e : ℕ}

private lemma degree_mul {f g : X → GL n ℂ}
    (hf : ∀ i, DegreeLE c d (fun x => glEntries (f x) i))
    (hg : ∀ i, DegreeLE c e (fun x => glEntries (g x) i)) :
    ∀ i, DegreeLE c (d+e) (fun x => glEntries (f x * g x) i) := by
  rintro ⟨(_|_), i, j⟩
  · simp_rw [glEntries, Units.val_mul, mul_apply]
    exact DegreeLE.sum (fun k => (hf (false, i, k)).mul (hg (false, k, j))) _
  · simp_rw [glEntries, _root_.mul_inv_rev, Units.val_mul, mul_apply]
    rw [add_comm]
    exact DegreeLE.sum (fun k => (hg (true, i, k)).mul (hf (true, k, j))) _

private lemma degree_weighted {w : n → ℤ} (hw : ∀ i, (w i).natAbs ≤ d)
    (b : GL n ℂ) {u : X → ℂˣ}
    (hu : DegreeLE c 1 (fun x => (u x).val))
    (hv : DegreeLE c 1 (fun x => ((u x)⁻¹).val)) :
    ∀ i, DegreeLE c d (fun x => glEntries (weightedBasisHom w b (u x)) i) := by
  have aux (z : ℤ) (hz : z.natAbs ≤ d) :
      DegreeLE c d (fun x => (u x ^ z).val) := by
    cases z with
    | ofNat n =>
      simp only [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val]
      exact (hu.pow n).mono (by rwa [mul_one])
    | negSucc n =>
      simp only [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val]
      exact (hv.pow _).mono (by rwa [mul_one])
  simp_rw [weightedBasisHom_apply]
  apply degree_mul (e := 0) _ (fun _ => degreeLE_const _)
  rw [← zero_add d]
  apply degree_mul (fun _ => degreeLE_const _)
  rintro ⟨(_|_), i, j⟩
  · simp_rw [glEntries, weightDiag_val, diagonal_apply]
    split_ifs
    · exact aux _ (hw _)
    · exact degreeLE_const _
  · simp_rw [glEntries, ← map_inv, weightDiag_val, diagonal_apply, _root_.inv_zpow, ← _root_.zpow_neg]
    split_ifs
    · exact aux _ (by rw [Int.natAbs_neg]; exact hw _)
    · exact degreeLE_const _

end

private def toric {k : ℕ} (x : Fin k → ℂˣ) : Bool × Fin k → ℂ
  | (false, i) => (x i).val
  | (true, i) => ((x i)⁻¹).val

variable {w : n → ℤ} {W : ℕ}

private lemma parametrize (hw : ∀ i, (w i).natAbs ≤ W)
    (b : GL n ℂ) (l : List GalC) :
    ∃ f : (Fin l.length → ℂˣ) → GL n ℂ,
      range f = (l.map (fun σ => range (weightedBasisHom w (twist σ b)))).prod ∧
      ∀ i, DegreeLE toric (l.length * W) (fun x => glEntries (f x) i) := by
  induction l with
  | nil =>
    exact ⟨fun _ => 1, range_const, fun _ => degreeLE_const _⟩
  | cons σ l ih =>
    obtain ⟨f, e, hf⟩ := ih
    let h := weightedBasisHom w (twist σ b)
    rw [List.length_cons]
    refine ⟨fun x => h (x 0) * f (Fin.tail x), ?_, ?_⟩
    · rw [List.map_cons, List.prod_cons, ← e]
      apply Subset.antisymm (range_subset_iff.mpr fun _ =>
        mul_mem_mul (mem_range_self _) (mem_range_self _))
      rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨y, rfl⟩, rfl⟩
      exact ⟨Fin.cons a y, by simp only [Fin.cons_zero, Fin.tail_cons]⟩
    · rw [Nat.succ_mul, add_comm _ W]
      apply degree_mul (degree_weighted hw _
        (degreeLE_coord (c := toric) (false, 0))
        (degreeLE_coord (c := toric) (true, 0)))
      refine fun i => (hf i).comp_one ?_
      rintro ⟨(_|_), j⟩
      · exact degreeLE_coord (c := toric) (false, j.succ)
      · exact degreeLE_coord (c := toric) (true, j.succ)

private lemma tests_weighted (hw : ∀ i, (w i).natAbs ≤ W)
    (b : GL n ℂ) :
    ByTests glEntries (connectedBound (card n) W)
      (fun x => x ∈ zSubgroupClosureOver ℚ (range (weightedBasisHom w b))) := by
  obtain ⟨l, he, hl⟩ := exists_word_weighted w b
  obtain ⟨f, e, hf⟩ := parametrize hw b l
  let D := 3 + 2 * card n ^ 2 * W
  have hD : 3 ≤ D := Nat.le_add_right ..
  have hd : l.length * W ≤ D := (Nat.mul_le_mul_right _ hl).trans (Nat.le_add_left ..)
  have hc : card (Bool × Fin l.length) ≤ 4 * card n ^ 2 := by
    rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    omega
  let eqn i (z : Bool × Fin l.length → ℂ) := z (false, i) * z (true, i) - 1
  have hb z : z ∈ range toric ↔ ∀ i, eqn i z = 0 := by
    simp only [eqn, sub_eq_zero]
    constructor
    · rintro ⟨x, rfl⟩ i
      exact (x i).val_inv
    · intro h
      refine ⟨fun i => ⟨_, _, h i, (mul_comm ..).trans (h i)⟩, ?_⟩
      funext p
      rcases p with ⟨(_|_), _⟩ <;> rfl
  have hbe i : DegreeLE id D (eqn i) :=
    (((degreeLE_coord (false, i)).mul (degreeLE_coord (true, i))).sub (degreeLE_const 1)).mono
      (by omega)
  refine ((byTests_image (c := glEntries) (v := glEntries ∘ f) hD hb hbe
      (fun i => (hf i).mono hd)).mono
      (eliminationBound_mono hc le_rfl (by omega))).congr ?_
  intro x
  rw [range_comp, e, he]
  apply propext
  refine ⟨?_, mem_image_of_mem _⟩
  rintro ⟨y, hy, h⟩
  have : y = x := Units.ext (Matrix.ext fun i j => congrFun h (false, i, j))
  exact this ▸ hy

private lemma degree_left (a : GL n ℂ) :
    ∀ i, DegreeLE glEntries 1 (fun x => glEntries (a*x) i) :=
  degree_mul (f := fun _ => a) (g := fun x => x) (c := glEntries)
    (d := 0) (e := 1) (fun _ => degreeLE_const _) degreeLE_coord

private lemma cutOut_of_tests {d}
    (h : ByTests glEntries d (fun x => x ∈ G)) (hi : ZIrreducible (G : Set (GL n ℂ))) :
    CutOut glEntries d (G : Set (GL n ℂ)) := by
  refine h.cutOut_subgroup degree_left
    (fun a => degree_mul (g := fun _ => a) (f := fun x => x) (c := glEntries)
      (d := 1) (e := 0) degreeLE_coord (fun _ => degreeLE_const _)) ?_ ?_
  · rintro ⟨(_|_), i, j⟩
    · exact degreeLE_coord (c := glEntries) (true, i, j)
    · simp_rw [glEntries, inv_inv]
      exact degreeLE_coord (c := glEntries) (false, i, j)
  · intro s hs hf
    let t := {p ∈ s | ∃ x ∈ G, p x ≠ 0}
    have : Finite t := hs.subset (sep_subset ..)
    have hc (i : t) : ZClosed {x | i.val x = 0} := by
      obtain ⟨p, _, he⟩ := degreeLE_iff.mp (hf i.val i.prop.1)
      exact ((regular_glEntries.mv_aeval p).congr he).zClosed_eq_zero
    by_contra! hbad
    obtain ⟨i, hsub⟩ := hi.subset_iUnion hc (fun x hx =>
      let ⟨p, hp, h0, hne⟩ := hbad x hx
      mem_iUnion.mpr ⟨⟨p, hp, hne⟩, h0⟩)
    obtain ⟨x, hx, hne⟩ := i.prop.2
    exact hne (hsub hx)

/-- Group is cut out by rational equations through degree d. -/
def Cut (G : Subgroup (GL n ℂ)) (d : ℕ) : Prop :=
  ∀ g, (∀ p ∈ GLRelations ℚ G, p.totalDegree ≤ d →
    MvPolynomial.aeval (glEntries g) p = 0) → g ∈ G

private lemma cut_of_definedOver_rat {G : Subgroup (GL n ℂ)} {d : ℕ}
    (hr : DefinedOver ℚ (G : Set (GL n ℂ)))
    (hc : CutOut glEntries d (G : Set (GL n ℂ))) :
    Cut G d := by
  intro x h
  apply (hc.mem_iff x).mpr
  intro p hp hp0
  let c := Module.Free.chooseBasis ℚ ℂ
  obtain ⟨I, q, rfl⟩ := exists_poly_sum_map c p
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro i hi
  have hv := h (q i) (hr.mem_GLRelations_of_sum c.linearIndependent
      (mem_GLRelations.mpr hp0) i hi) (le_trans
        (Finset.sup_mono (support_subset_of_eq_sum_map c.linearIndependent rfl hi)) hp)
  rw [map_smul, MvPolynomial.aeval_map_algebraMap, hv, smul_zero]

lemma basis {M : MHS n} {b} (h : Reach M b) :
    ∃ (w : n → ℤ) (g : GL n ℂ),
      (∀ j, (w j).natAbs ≤ b) ∧ M.mu = weightedBasisHom w g := by
  obtain ⟨g,i,e⟩ := glCols_of_iSup _ M.iSup_piece
  have hb j : (i j).1.natAbs ≤ b := h _ fun hbot => by
    have hz := e j
    rw [hbot, Submodule.mem_bot] at hz
    exact gl_mulVec_ne_zero g
      (show Pi.single j (1 : ℂ) ≠ 0 from fun q => by simpa using congrFun q j)
      (by simpa [mulVec_single_one] using hz)
  let w j := (i j).1
  have he : M.mu = weightedBasisHom w g := by
    refine MonoidHom.ext fun u => (eq_weightedBasisHom_iff ..).mpr fun j => ?_
    simp [w, MHS.mu_apply, M.action_mulVec _ (e j), hodgeChar_apply]
  exact ⟨w,g,hb,he⟩

lemma cut [RatGenMHS] {M : MHS n} {b} (h : Reach M b) :
    Cut M.mt (A3.connectedBound (Fintype.card n) b) := by
  obtain ⟨w,g,hb,he⟩ := basis h
  rw [RatGenMHS.eq, he]
  apply cut_of_definedOver_rat (definedOver_zSubgroupClosureOver _ _)
  apply cutOut_of_tests (tests_weighted hb g)
  obtain ⟨l,hl,-⟩ := exists_word_weighted w g
  rw [← hl]
  apply zIrreducible_list_prod
  intro σ
  rw [← image_univ]
  exact zIrreducible_univ_units.image (regular_weightedBasisHom _ _)

end OAI.NumberTheory.Transcendence.GeometricPeriods.Direct.Yard
