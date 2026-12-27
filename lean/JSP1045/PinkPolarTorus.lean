import JSP1045.PinkPolarChart
import JSP1045.PinkGrowthAffine

/-! Commuting complex translations and polynomial estimates on their
ambient matrix entries. -/
noncomputable section
namespace JSP1045.PinkBridge.PolarPlane
open OAI.AlgebraicGeometry.ZilberPink Pink Hodge PointedDomain PurePeriod
open OAI.NumberTheory.Transcendence Groups Matrix Analytic Set Filter Topology
open scoped PointedDomain Matrix.Norms.Operator Plot RealApproximation Satin
open scoped OAI.NumberTheory.Transcendence.PeriodRelations.ZetaDeterminant
open JSP1045.PinkGrowth
attribute [local instance 100] LieRing.ofAssociativeRing

variable {G : QGrp} {ι α : Type} [Fintype ι] [Fintype α] {n : ι → RealLie G}

lemma τ_hol (n : ι → RealLie G) (z : ι → ℂ) : HolAt (τ n) z := by
  let a : (ι → ℂ) →ₗ[ℂ] G.lie := ∑ i, (LinearMap.proj i).smulRight (n i).val
  have e : τ n = G.ex ∘ a := by
    funext y; simp [τ,a]
  rw [e]
  exact (G.hol_ex _).comp (regAt_clm a.toContinuousLinearMap)

lemma τ_add (pair : ∀ i j, ⁅n i,n j⁆ = 0) (x y : ι → ℂ) :
    τ n (x+y) = τ n x * τ n y := by
  have b (i j) : ⁅(n i).val,(n j).val⁆ = 0 := congrArg Subtype.val (pair i j)
  simp only [τ,Pi.add_apply,add_smul,Finset.sum_add_distrib]
  apply G.ex_add
  have u : ⁅∑ i, x i • (n i).val, ∑ i, y i • (n i).val⁆ = 0 := by
    simp only [lie_sum, sum_lie,smul_lie,lie_smul,b,smul_zero,Finset.sum_const_zero]
  exact sub_eq_zero.mp (congrArg Subtype.val u)

lemma τ_neg (n : ι → RealLie G) (x : ι → ℂ) : τ n (-x) = (τ n x)⁻¹ := by
  simp only [τ,Pi.neg_apply,neg_smul,Finset.sum_neg_distrib,G.ex_neg]

private lemma poly_soft {I Y : Type} [Fintype I] [DecidableEq I] {l : Filter Y} {r : Y → ℝ}
    (X : Y → Matrix I I ℂ) (softX : Soft l r X) :
    Soft l r (fun y => ∑ i ∈ Finset.range (Fintype.card I), (i.factorial : ℂ)⁻¹ • (X y)^i) := by
  refine Soft.sum (s := Finset.range (Fintype.card I))
    (f := fun i y => (i.factorial : ℂ)⁻¹ • (X y)^i) ?_
  intro i _
  exact (Soft.const (i.factorial : ℂ)⁻¹).smul (softX.pow i)

private lemma soft_exp {Y : Type} {l : Filter Y} {r : Y → ℝ} (X : Y → G.lie)
    (softX : Soft l r (fun y => (X y).val)) (nil : ∀ y, IsNilpotent (X y).val) :
    Soft l r (fun y => G.mat (G.ex (X y))) := by
  apply (poly_soft _ softX).congr
  refine .of_forall fun y => ?_
  change _ = (G.ex (X y)).val.val
  rw [nil_curve (nil y),nilExp_val_sum (nil y)]
  exact Finset.sum_congr rfl fun i _ => by rw [← Rat.cast_smul_eq_qsmul ℂ,Rat.cast_inv,Rat.cast_natCast]

lemma τ_soft {Y : Type} {l : Filter Y} {r : Y → ℝ} {z : Y → ι → ℂ}
    (H : RealLie G) (pos : ∀ i, ⁅H,n i⁆ = n i) (h : Soft l r z) :
    Soft l r (fun y => G.mat (τ n (z y))) := by
  let X (y : Y) : G.lie := ∑ i, z y i • (n i).val
  have softX : Soft l r (fun y => (X y).val) := by
    have e (y) : (X y).val = ∑ i, z y i • (n i).val.val := by
      exact map_sum (G.lie.subtype : G.lie →ₗ[ℂ] G.Mat) _ _
    simp_rw [e]
    exact Soft.sum (f := fun i y => z y i • (n i).val.val) fun i _ =>
      (h.apply i).smul (.const _)
  have d (i) : ⁅H.val,(n i).val⁆ = (n i).val := congrArg Subtype.val (pos i)
  have nil (y) : IsNilpotent (X y).val := nil_of_unit (H := H.val) (E := X y)
    (by simp only [X,lie_sum,lie_smul,d])
  exact soft_exp X softX nil

lemma τ_soft_inv {Y : Type} {l : Filter Y} {r : Y → ℝ} {z : Y → ι → ℂ}
    (H : RealLie G) (pos : ∀ i, ⁅H,n i⁆ = n i) (h : Soft l r z) :
    Soft l r (fun y => G.mat ((τ n (z y))⁻¹)) := by
  simp_rw [← τ_neg]
  exact τ_soft H pos h.neg

end JSP1045.PinkBridge.PolarPlane
#print axioms JSP1045.PinkBridge.PolarPlane.τ_hol
#print axioms JSP1045.PinkBridge.PolarPlane.τ_add
#print axioms JSP1045.PinkBridge.PolarPlane.τ_soft_inv
