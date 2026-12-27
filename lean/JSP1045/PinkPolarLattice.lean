import JSP1045.PinkPolarAction
import OAI.AlgebraicGeometry.ZilberPink.Pink.IntegralNilpotents
import JSP1045.PinkPureAction

/-! Full real lattices of radial translations in every arithmetic level.
The denominator calculation adapts LieSubquotient.lift_den from
OpenAI/math, Pink/IntegralNilpotents.lean, to arbitrary rational lifts. -/
noncomputable section
namespace JSP1045.PinkBridge
open OAI.AlgebraicGeometry.ZilberPink Pink Pink.PointedDomain
open OAI.NumberTheory.Transcendence Groups Matrix QGrp Hodge
open Filter Set Topology
open scoped Matrix.Norms.Operator
attribute [local instance 100] LieRing.ofAssociativeRing

variable {m : PointedDomain} {I : Type} [Fintype I] [DecidableEq I]

private lemma lift_denominator (G : QGrp) (L : (I → ℂ) →ₗ[ℂ] G.lie)
    (rat : ∀ σ v, L (twist σ v) = G.lieGal σ (L v)) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ z : I → ℤ, (c : ℂ) • (L (Int.cast ∘ z)).val ∈ G.integralNilpotent := by
  let e (k : I) : I → ℂ := Pi.single k 1
  let f (a : I × G.n × G.n) := (L (e a.1)).val a.2.1 a.2.2
  have hr (a) : f a ∈ range (algebraMap ℚ ℂ) := by
    refine isRationalPoint_iff.mp fun σ _ => ?_
    have h : twist σ (e a.1) = e a.1 := by
      funext j
      change σ (e a.1 j) = e a.1 j
      unfold e
      simp only [Pi.single_apply]; split <;> simp
    exact congrArg (fun X : G.lie => X.val a.2.1 a.2.2)
      ((rat σ _).symm.trans (congrArg L h))
  choose q hq using hr
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors ℤ) Finset.univ q
  have col (k) : (d.val : ℂ) • (L (e k)).val ∈ G.integralNilpotent := by
    intro i j
    let a := (k,i,j)
    obtain ⟨n,hn⟩ := hd a (Finset.mem_univ _)
    refine Subring.mem_bot.mpr ⟨n,?_⟩
    change (n : ℂ) = d.val * f a
    rw [← hq]
    simpa using congrArg (algebraMap ℚ ℂ) hn
  refine ⟨d.val, Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero d.property), fun z => ?_⟩
  rw [Complex.ofReal_intCast]
  let f' : (I → ℂ) →ₗ[ℂ] G.Mat := (d.val : ℂ) • (G.lie.toSubmodule.subtype ∘ₗ L)
  change f' _ ∈ _
  have v : (Int.cast ∘ z : I → ℂ) = ∑ k, (z k : ℂ) • e k := by
    funext k
    simp [e,Finset.sum_apply,Pi.single_apply]
  rw [v,map_sum]
  refine sum_mem fun k _ => ?_
  rw [map_smul, Int.cast_smul_eq_zsmul]
  exact zsmul_mem (col k) _

private lemma radial_integral {G : QGrp} {X : G.lie}
    (w : X ∈ G.unipRad.skin) (h : X.val ∈ G.integralNilpotent) :
    G.ex (((Fintype.card G.n).factorial : ℂ) • X) ∈ G.pts ℤ := by
  have nil : IsNilpotent X.val := by
    obtain ⟨a,ha⟩ := G.rind_drop.log_surj w
    rw [← ha]
    exact isNilpotent_nilLog (G.rind_drop.unip' a)
  let c : ℂ := (Fintype.card G.n).factorial
  have j : ((nilExp (c • X.val))⁻¹).val ∈ G.integralNilpotent := by
    simpa [nilExp_neg] using (crust (G := G) nil.neg (neg_mem h))
  apply mem_subpoints_int.mpr
  rw [ex_nil (c • X) (nil.smul c)]
  rintro (⟨_|_,k,l⟩)
  · exact Subring.mem_bot.mp (crust nil h k l)
  · exact Subring.mem_bot.mp (j k l)

theorem radical_lattice (K : m.Level) (L : (I → ℂ) →ₗ[ℂ] m.P.lie)
    (rat : ∀ σ v, L (twist σ v) = m.P.lieGal σ (L v))
    (mem : ∀ v, L v ∈ m.P.unipRad.skin) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ z : I → ℤ, m.P.ex (L ((c : ℂ) • (Int.cast ∘ z))) ∈ m.Gamma K := by
  obtain ⟨c,hc,i⟩ := lift_denominator m.P L rat
  let U := (m.Gamma K).subgroupOf (m.P.pts ℤ)
  haveI : U.FiniteIndex := ⟨(m.peak_arithmetic K).commensurable.vle'⟩
  let n := U.normalCore.index
  have hn : n ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  let d := (Fintype.card m.P.n).factorial
  have hd : d ≠ 0 := Nat.factorial_ne_zero _
  refine ⟨n * (d * c),mul_ne_zero (Nat.cast_ne_zero.mpr hn)
    (mul_ne_zero (Nat.cast_ne_zero.mpr hd) hc),fun z => ?_⟩
  let Y := (c : ℂ) • L (Int.cast ∘ z)
  have hy := radial_integral (X := Y) (m.P.unipRad.skin.smul_mem _ (mem _)) (i z)
  let a : m.P.pts ℤ := ⟨m.P.ex ((d:ℂ) • Y),hy⟩
  have ha : a ^ n ∈ U := U.normalCore_le (U.normalCore.pow_index_mem a)
  rw [map_smul,Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_natCast,
    mul_smul,mul_smul,Nat.cast_smul_eq_nsmul,m.P.ex_nsmul]
  exact ha

#print axioms radical_lattice
end JSP1045.PinkBridge
