import JSP1045.AdeleLatticeRows

/-! Every integral basis of the row lattice gives a rational change of frame
which is integral and invertible at all finite places. -/

noncomputable section
namespace JSP1045.Adelic
open Matrix Set Topology
open OAI.NumberTheory.Transcendence Modularity Groups
open Module (Basis)

variable {n : Type} [Fintype n] [DecidableEq n]

private lemma rational_rows (a : GL n Af) (b : Basis n ℤ (rows a)) :
    ∃ q : GL n ℚ, (∀ i j, (q.val i j : ℝ) = (b i : n → ℝ) j) ∧
      ∀ i j, (GeneralLinearGroup.map Af.rat q * a).val i j ∈ Af.O := by
  choose x he hi using fun i => (show ∃ x : n → ℚ, Rat.cast ∘ x = (b i : n → ℝ) ∧
    ∀ j, ((Af.rat ∘ x) ᵥ* a.val) j ∈ Af.O from (b i).property)
  let c := b.ofZLatticeBasis ℝ (rows a)
  have ec : (algebraMap ℚ ℝ).mapMatrix (Matrix.of x) = Matrix.of (⇑c) := by
    ext i j
    rw [Matrix.of_apply, show c i = (b i : n → ℝ) from Basis.ofZLatticeBasis_apply ..]
    exact congrFun (he i) j
  have hd : (Matrix.of x).det ≠ 0 := by
    intro h
    apply ((Pi.basisFun ℝ n).isUnit_det c).ne_zero
    rw [Pi.basisFun_det_apply, ← ec, ← RingHom.map_det, h, map_zero]
  refine ⟨GeneralLinearGroup.mkOfDetNeZero _ hd,fun i j => congrFun (he i) j,fun i j => ?_⟩
  exact hi i j

private lemma rational_coordinates {a : GL n Af} {b : Basis n ℤ (rows a)}
    {q : GL n ℚ} (hq : ∀ i j, (q.val i j : ℝ) = (b i : n → ℝ) j)
    (x : n → ℚ) (hx : ∀ j, ((Af.rat ∘ x) ᵥ* a.val) j ∈ Af.O) :
    ∃ z : n → ℤ, (Int.cast ∘ z) ᵥ* q.val = x := by
  let v : rows a := ⟨Rat.cast ∘ x,x,rfl,hx⟩
  refine ⟨fun i => b.repr v i, funext fun j => ?_⟩
  apply Rat.cast_injective (α := ℝ)
  have e := congrArg (fun y : rows a => (y : n → ℝ) j) (b.sum_repr v)
  simpa [vecMul, dotProduct, hq, zsmul_eq_mul, v, -Basis.sum_repr] using e

private lemma inverse_integral {a : GL n Af} {b : Basis n ℤ (rows a)}
    {q : GL n ℚ} (hq : ∀ i j, (q.val i j : ℝ) = (b i : n → ℝ) j) (i j : n) :
    (GeneralLinearGroup.map Af.rat q * a)⁻¹.val i j ∈ Af.O := by
  let Q := GeneralLinearGroup.map Af.rat q
  have dense : DenseRange (fun x : n → ℚ => Af.rat ∘ x) :=
    DenseRange.piMap (f := fun _ : n => Af.rat) (fun _ => Af.dense_rat)
  have c (A : Matrix n n Af) (k : n) : Continuous (fun v : n → Af => (v ᵥ* A) k) := by
    simp only [vecMul, dotProduct]
    exact continuous_finsetSum _ fun l _ => (continuous_apply _).mul continuous_const
  have hc : IsOpen {v : n → Af | ∀ k, (v ᵥ* a.val) k ∈ Af.O} := by
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun k => Af.isOpen_O.preimage (c _ _)
  have ext (v : n → Af) (hv : ∀ k, (v ᵥ* a.val) k ∈ Af.O) :
      (v ᵥ* Q⁻¹.val) j ∈ Af.O := by
    by_contra h
    have op := hc.inter ((Af.isCompact_O.isClosed.isOpen_compl).preimage (c Q⁻¹.val j))
    obtain ⟨x,hx,hne⟩ := dense.exists_mem_open op ⟨v,hv,h⟩
    obtain ⟨z,hz⟩ := rational_coordinates hq x hx
    apply hne
    change ((Af.rat ∘ x) ᵥ* Q⁻¹.val) j ∈ Af.O
    have hg : Af.rat ∘ x = (Af.rat ∘ (Int.cast ∘ z)) ᵥ* Q.val := by
      rw [← hz]
      exact funext (Af.rat.map_vecMul _ _)
    rw [hg, vecMul_vecMul, Units.mul_inv, vecMul_one]
    simp only [Function.comp_apply, map_intCast]
    exact intCast_mem _ _
  have he := ext (Pi.single i 1 ᵥ* a⁻¹.val) (fun k => by
    rw [vecMul_vecMul, Units.inv_mul, vecMul_one]
    by_cases h : k = i <;> simp [h])
  rw [vecMul_vecMul, single_one_vecMul] at he
  rw [_root_.mul_inv_rev]
  exact he

theorem row_basis (a : GL n Af) (b : Basis n ℤ (rows a)) :
    ∃ q : GL n ℚ, GeneralLinearGroup.map (algebraMap ℚ Af) q * a ∈ glLevel n ∧
      ∀ i j, (q.val i j : ℝ) = (b i : n → ℝ) j := by
  obtain ⟨q,hq,h⟩ := rational_rows a b
  refine ⟨q,mem_glLevel.mpr ?_,hq⟩
  rintro ⟨_|_,i,j⟩
  · exact h i j
  · exact inverse_integral hq i j

end JSP1045.Adelic
#print axioms JSP1045.Adelic.row_basis
