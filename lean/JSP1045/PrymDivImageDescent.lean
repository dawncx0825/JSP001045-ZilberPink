import JSP1045.PrymDivImageRange
import JSP1045.PrymDivBasicExists
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CyclotomicConjugation

/-! Existence and uniqueness of the arithmetic transport on the limiting
quotient. The target kills inertia, so cyclotomic conjugation carries the
whole kernel into the target kernel even for long monodromy blocks. -/
noncomputable section
set_option maxHeartbeats 360000
namespace JSP1045.Prym.Bank.ImageAt
open Matrix Function Filter _root_.Topology
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent HodgeMetric
open Lattice.Chart FlagGeneration.CurveDetection
open scoped Matrix.Norms.Elementwise
local notation "η" => algebraMap ℚ ℂ
local notation "ρ" => algebraMap ℚ ℚ_[2]
local notation "K" => ℚ_[2]
variable {n m : Type} [DecidableEq n] [Fintype n] [Fintype m] [DecidableEq m]

private lemma pass_kernel {T M N : GL n K} {c : K}
    (sc : CyclotomicConjugation.Scale c T.val M⁻¹.val N⁻¹.val)
    {A B : Matrix m n K} (ha : A.mulVecLin.ker = (M⁻¹.val - 1).mulVecLin.range)
    (hb : B * N.val = B) (v : n → K) (hv : A *ᵥ v = 0) :
    (B * T.val) *ᵥ v = 0 := by
  obtain ⟨k,_,l⟩ := sc
  have inv : B * N⁻¹.val = B := by
    rw [← hb,Matrix.mul_assoc,Units.mul_inv,Matrix.mul_one,hb]
  have fix (j : ℕ) : B * N⁻¹.val^j = B := by
    induction j with
    | zero => rw [pow_zero,Matrix.mul_one]
    | succ j ih => rw [pow_succ,← Matrix.mul_assoc,ih,inv]
  have hc : Continuous (fun A : Matrix n n K => B * A) :=
    continuous_const.matrix_mul continuous_id
  have e : B * (T.val * M⁻¹.val) = B * T.val := by
    refine tendsto_nhds_unique ((hc.tendsto _).comp l) ?_
    refine tendsto_const_nhds.congr fun i => ?_
    simp only [Function.comp_apply,← Matrix.mul_assoc,fix]
  obtain ⟨u,rfl⟩ := (show v ∈ (M⁻¹.val - 1).mulVecLin.range by rw [← ha]; exact hv)
  rw [Matrix.mulVecLin_apply,mulVec_mulVec,Matrix.mul_sub,Matrix.mul_assoc,e,
    Matrix.mul_one,sub_self,zero_mulVec]

private lemma descended {A B : Matrix m n K} (T : GL n K)
    (a : Surjective A.mulVec) (b : Surjective B.mulVec)
    (ker : ∀ v, A *ᵥ v = 0 → (B * T.val) *ᵥ v = 0) :
    ∃! Y : GL m K, Y.val * A = B * T.val := by
  obtain ⟨D,h⟩ := mulVec_surjective_iff_exists_right_inverse.mp a
  let U := B * T.val * D
  have e : U * A = B * T.val := by
    apply Matrix.mulVec_injective
    funext v
    unfold U
    rw [← mulVec_mulVec,← mulVec_mulVec]
    apply sub_eq_zero.mp
    rw [← Matrix.mulVec_sub]
    exact ker _ (by rw [Matrix.mulVec_sub,mulVec_mulVec,h,one_mulVec,sub_self])
  have s : Surjective U.mulVec := by
    intro v
    obtain ⟨u,rfl⟩ := b v
    obtain ⟨x,rfl⟩ := mulVec_surjective_iff_isUnit.mpr T.isUnit u
    exact ⟨A *ᵥ x,by rw [mulVec_mulVec,e,mulVec_mulVec]⟩
  refine ⟨(mulVec_surjective_iff_isUnit.mp s).unit,e,fun Z hz => ?_⟩
  apply Units.ext
  change Z.val = B * T.val * D
  rw [← hz,Matrix.mul_assoc,h,Matrix.mul_one]

variable [Current] {S D : Hall} {b : CurveInduction S} {o : Hom D b.Y.H}
    {x y : D.Pt} {V : Coeff (H b) n} {A C : Matrix m n ℂ}
    (R : ImageAt b (o.pt x) V A) (W : ImageAt b (o.pt y) V C)

theorem ytr (eq : ∀ s t h, V.P t = GeneralLinearGroup.map η (V.shift s t h) * V.P s) (epR : Surjective R.β.mulVec) (epW : Surjective W.β.mulVec)
    (ker : (R.β.map η).mulVecLin.ker = R.N.mulVecLin.range)
    (z : o.ψ b.t = 0) (p : D.Route x y) :
    ∃! Y : GL m K, ∀ (v : Arc b o z x) (w : Arc b o z y),
      Y.val * (R.row v).map ρ = (W.row w).map ρ * (V.tr _ _ (v.up w p)).val := by
  obtain ⟨g,r⟩ := (b.x.comp o).exists_pass
  obtain ⟨v⟩ := basic_exists o z x
  obtain ⟨w⟩ := basic_exists o z y
  let a := basicArc r.symm v
  let d := basicArc r.symm w
  have sc : CyclotomicConjugation.Scale
      (algebraMap ℤ_[2] K ((H b).chi 2 (v.up w p)).val)
      (V.tr _ _ (a.up d p)).val (V.tr _ _ a.inertia)⁻¹.val (V.tr _ _ d.inertia)⁻¹.val := by
    unfold a d
    rw [basic_up,basic_inertia,basic_inertia]
    exact CyclotomicConjugation.scales (H := D) (x := x) (y := y) v w p V.toArithmeticSystem
  obtain ⟨Y,hY,u⟩ := descended (V.tr _ _ (a.up d p))
    ((Matrix.surjective_mulVec_map_iff _ ρ).mpr (R.onto a epR))
    ((Matrix.surjective_mulVec_map_iff _ ρ).mpr (W.onto d epW))
    (pass_kernel sc (R.inertia_range eq ker a) (W.inertia_fix eq d))
  exact ⟨Y,fun i j => R.move eq W a i d j p Y.val hY,
    fun Z h => u Z (h a d)⟩

end JSP1045.Prym.Bank.ImageAt
#print axioms JSP1045.Prym.Bank.ImageAt.ytr
