import JSP1045.PinkGrowthLattice
import JSP1045.PinkGrowthAffine
import JSP1045.PinkPolarLattice

/-! Rational dilation eigenvectors have rational exponential curves and
positive integral periods at every arithmetic level. The integrality
argument uses crust from OpenAI/math, Pink/IntegralNilpotents. -/
noncomputable section
namespace JSP1045.PinkBridge
open OAI.AlgebraicGeometry.ZilberPink Pink PointedDomain
open OAI.NumberTheory.Transcendence Groups Set Filter Topology Matrix QGrp
open JSP1045.PinkGrowth
attribute [local instance 100] LieRing.ofAssociativeRing
variable {G : QGrp} {ι : Type} [Fintype ι]

lemma grid_rat (b : LieFrame G ι) {v : RealLie G} (hv : v ∈ b.grid) (σ : GalC) :
    G.lieGal σ v.val = v.val := by
  induction hv using Submodule.span_induction with
  | mem x h => obtain ⟨i,rfl⟩ := h; rw [b.agree]; exact b.r σ i
  | zero => exact map_zero _
  | add x y _ _ u t =>
    change G.lieGal σ (x.val+y.val) = _
    rw [map_add,u,t]; rfl
  | smul a x _ u =>
    change G.lieGal σ (a • x.val) = _
    rw [map_zsmul,u]; rfl

lemma axis_clear {X : G.lie} (hr : ∀ σ, G.lieGal σ X = X) :
    ∃ n : ℕ, 0 < n ∧ (n:ℂ) • X.val ∈ G.integralNilpotent := by
  have r (a : G.n × G.n) : X.val a.1 a.2 ∈ range (algebraMap ℚ ℂ) :=
    isRationalPoint_iff.mp fun σ _ => congrArg (fun Y : G.lie => Y.val a.1 a.2) (hr σ)
  choose q hq using r
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors ℤ) Finset.univ q
  have e : (d.val : ℂ) • X.val ∈ G.integralNilpotent := by
    intro i j
    obtain ⟨n,hn⟩ := hd (i,j) (Finset.mem_univ _)
    refine Subring.mem_bot.mpr ⟨n,?_⟩
    change (n : ℂ) = d.val * X.val i j
    rw [← hq (i,j)]
    simpa using congrArg (algebraMap ℚ ℂ) hn
  refine ⟨d.val.natAbs,Int.natAbs_pos.mpr (nonZeroDivisors.ne_zero d.property),?_⟩
  rcases le_total 0 d.val with h | h
  · rwa [← Int.cast_natCast,Int.natCast_natAbs,abs_of_nonneg h]
  rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_nonpos h,Int.cast_neg,neg_smul]
  exact neg_mem e

lemma axis_int {X : G.lie} (nil : IsNilpotent X.val) (u : X.val ∈ G.integralNilpotent) :
    G.ex (((Fintype.card G.n).factorial : ℂ) • X) ∈ G.pts ℤ := by
  let c : ℂ := (Fintype.card G.n).factorial
  have j : ((nilExp (c • X.val))⁻¹).val ∈ G.integralNilpotent := by
    simpa [nilExp_neg] using (crust (G := G) nil.neg (neg_mem u))
  apply mem_subpoints_int.mpr
  rw [ex_nil (c • X) (nil.smul c)]
  rintro (⟨_|_,k,l⟩)
  · exact Subring.mem_bot.mp (crust nil u k l)
  · exact Subring.mem_bot.mp (j k l)

theorem axis_period (m : PointedDomain) (b : LieFrame m.P ι) {v H : RealLie m.P}
    (hv : v ∈ b.grid) (h : ⁅H,v⁆ = v) (K : m.Level) :
    ∃ n : ℕ, 0 < n ∧ m.P.ex (n • v.val) ∈ m.Gamma K ∧
      ∀ t : ℚ, m.P.ex (t • v.val) ∈ m.P.pts ℚ := by
  have nil := nil_of_unit (show ⁅H.val,v.val⁆ = v.val from congrArg Subtype.val h)
  obtain ⟨d,hd,i⟩ := axis_clear (grid_rat b hv)
  let U := (m.Gamma K).subgroupOf (m.P.pts ℤ)
  haveI : U.FiniteIndex := ⟨(m.peak_arithmetic K).commensurable.vle'⟩
  let n := U.normalCore.index
  have hn : n ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  let c := (Fintype.card m.P.n).factorial
  have hc : 0 < c := Nat.factorial_pos _
  refine ⟨n * (c * d),Nat.mul_pos (Nat.pos_of_ne_zero hn) (Nat.mul_pos hc hd),?_,fun t => ?_⟩
  · let Y := (d : ℂ) • v.val
    let a : m.P.pts ℤ := ⟨m.P.ex ((c:ℂ) • Y),axis_int (X := Y) (nil.smul _) i⟩
    have ha : a ^ n ∈ U := U.normalCore_le (U.normalCore.pow_index_mem a)
    rw [mul_smul,mul_smul,m.P.ex_nsmul]
    simp only [a,Y,Nat.cast_smul_eq_nsmul] at ha
    exact ha
  apply mem_subpoints.mpr
  intro σ _
  rw [← Rat.cast_smul_eq_qsmul ℂ]
  change twist σ (m.P.ex _).val = _
  rw [ex_nil _ (nil.smul _),twist_nilExp]
  exact congrArg nilExp (congrArg Subtype.val (show m.P.lieGal σ ((t:ℂ) • v.val) = _ by
    rw [map_smulₛₗ,grid_rat b hv,map_ratCast]))
end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.axis_period
