import OAI.NumberTheory.Transcendence.Groups.Arith.Levels
import OAI.NumberTheory.Transcendence.Arith.Geometry.Count

/-! The rational rows taking an adelic frame to integral rows, viewed in
real coordinates. This full lattice recovers the entire adelic lattice by
density, including the integrality condition for the inverse change of basis. -/

noncomputable section
namespace JSP1045.Adelic

open Matrix Set Topology
open OAI.NumberTheory.Transcendence Modularity Groups
open Module (Basis)
variable {n : Type} [Fintype n] [DecidableEq n]

private lemma int_clear (x : Af) : ∃ d : ℤ, d ≠ 0 ∧ (d : Af) * x ∈ Af.O := by
  obtain ⟨b,hb,h⟩ := Af.exists_denom x
  have e : b * (b.den : ℚ) = b.num := by simp
  have h' := Af.O.mul_mem (natCast_mem Af.O b.den) h
  rw [← mul_assoc, mul_comm _ (Af.rat b), ← map_natCast Af.rat, ← map_mul, e,
    map_intCast] at h'
  exact ⟨b.num, Rat.num_ne_zero.mpr hb, h'⟩

theorem clear_family {ι : Type} [Fintype ι] (f : ι → Af) :
    ∃ d : ℤ, d ≠ 0 ∧ ∀ i, (d : Af) * f i ∈ Af.O := by
  choose b hn h using fun i => int_clear (f i)
  refine ⟨∏ i, b i, Finset.prod_ne_zero_iff.mpr (fun i _ => hn i), fun i => ?_⟩
  obtain ⟨t,ht⟩ := Finset.dvd_prod_of_mem b (Finset.mem_univ i)
  rw [ht, Int.cast_mul, mul_comm (b i : Af), mul_assoc]
  exact Af.O.mul_mem (intCast_mem Af.O _) (h i)

def rows (a : GL n Af) : Submodule ℤ (n → ℝ) where
  carrier := {v | ∃ x : n → ℚ, (Rat.cast ∘ x) = v ∧ ∀ j, ((Af.rat ∘ x) ᵥ* a.val) j ∈ Af.O}
  zero_mem' := by
    refine ⟨0, by ext; simp, fun j => ?_⟩
    rw [show Af.rat ∘ (0 : n → ℚ) = 0 by ext; simp, zero_vecMul]
    exact zero_mem _
  add_mem' := by
    rintro _ _ ⟨x,rfl,hx⟩ ⟨y,rfl,hy⟩
    refine ⟨x+y, by ext; simp, fun j => ?_⟩
    rw [show Af.rat ∘ (x+y) = Af.rat ∘ x + Af.rat ∘ y by funext i; simp,
      add_vecMul]
    exact Af.O.add_mem (hx j) (hy j)
  smul_mem' := by
    rintro m _ ⟨x,rfl,hx⟩
    refine ⟨m • x, by ext; simp [zsmul_eq_mul], fun j => ?_⟩
    rw [show Af.rat ∘ (m • x) = m • (Af.rat ∘ x) by funext i; simp,
      smul_vecMul]
    exact Af.O.zsmul_mem (hx j) m

theorem rows_denominator (a : GL n Af) :
    ∃ d : ℤ, d ≠ 0 ∧ ∀ x ∈ rows a, ∀ i, ∃ z : ℤ, (z : ℝ) = d * x i := by
  obtain ⟨d,hd,h⟩ := clear_family (fun i : n × n => a⁻¹.val i.1 i.2)
  refine ⟨d,hd,?_⟩
  rintro _ ⟨x,rfl,hx⟩ i
  have hm : Af.rat ((d : ℚ) * x i) ∈ Af.O := by
    rw [map_mul, map_intCast]
    let y := (Af.rat ∘ x) ᵥ* a.val
    have e : y ᵥ* a⁻¹.val = Af.rat ∘ x := by
      rw [show y = _ from rfl, vecMul_vecMul, Units.mul_inv, vecMul_one]
    change (d : Af) * (Af.rat ∘ x) i ∈ Af.O
    rw [← e, vecMul, dotProduct, Finset.mul_sum]
    apply Af.O.sum_mem
    intro j _
    rw [mul_left_comm]
    exact Af.O.mul_mem (hx j) (h (j,i))
  obtain ⟨z,hz⟩ := (Af.rat_mem_O _).mp hm
  exact ⟨z, by simpa using congrArg (Rat.cast : ℚ → ℝ) hz⟩

instance rows_discrete (a : GL n Af) : DiscreteTopology (rows a) := by
  obtain ⟨d,hd,h⟩ := rows_denominator a
  let U := {x : n → ℝ | ∀ i, |(d : ℝ) * x i| < 1}
  have op : IsOpen U := by
    rw [show U = ⋂ i : n, {x : n → ℝ | |(d : ℝ) * x i| < 1} by ext; simp [U]]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt (continuous_const.mul (continuous_apply i)).abs continuous_const
  refine discreteTopology_iff_isOpen_singleton_zero.mpr ⟨U,op,?_⟩
  ext x
  rw [mem_preimage, mem_singleton_iff]
  constructor
  · intro hx
    refine Subtype.ext (funext fun i => ?_)
    obtain ⟨z,hz⟩ := h _ x.property i
    have hi : |(d : ℝ) * x.val i| < 1 := hx i
    rw [← hz, ← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at hi
    apply (mul_eq_zero.mp _).resolve_left (Int.cast_ne_zero.mpr hd)
    rw [← hz, hi, Int.cast_zero]
  · rintro rfl
    simp [U]

instance rows_lattice (a : GL n Af) : IsZLattice ℝ (rows a) where
  span_top := by
    obtain ⟨d,hd,h⟩ := clear_family (fun i : n × n => a.val i.1 i.2)
    apply top_unique
    rw [← (Pi.basisFun ℝ n).span_eq]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    have hm : (d : ℝ) • (Pi.basisFun ℝ n i) ∈ rows a := by
      refine ⟨Pi.single i (d : ℚ),?_,fun j => ?_⟩
      · funext j
        by_cases hi : j = i <;> simp [hi]
      rw [show Af.rat ∘ Pi.single i (d : ℚ) = Pi.single i (d : Af) by
        funext j; by_cases hi : j = i <;> simp [hi], single_vecMul]
      exact h (i,j)
    have := Submodule.smul_mem (Submodule.span ℝ ((rows a) : Set (n → ℝ))) (d : ℝ)⁻¹
      (Submodule.subset_span hm)
    rwa [inv_smul_smul₀ (Int.cast_ne_zero.mpr hd)] at this

end JSP1045.Adelic
#print axioms JSP1045.Adelic.rows_discrete
#print axioms JSP1045.Adelic.rows_lattice
