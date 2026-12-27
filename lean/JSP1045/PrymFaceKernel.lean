import JSP1045.PrymCarryRow

/-! Compute the de Rham kernel using any compatible limit on one arc. -/
noncomputable section
set_option maxHeartbeats 320000
namespace JSP1045.Prym.Bank.ImageAt
open Matrix Module OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent HodgeMetric
open Lattice.Chart FlagGeneration.CurveDetection
open scoped Matrix.Norms.Elementwise
local notation "η" => algebraMap ℚ ℂ
local notation "ρ" => algebraMap ℚ ℚ_[2]
variable {n m : Type} [DecidableEq n] [Fintype n] [Fintype m]

variable [Current] {S D : Hall} {b : CurveInduction S} {o : Hom D b.Y.H}
    {z : o.ψ b.t = 0} {x : D.Pt} {V : Coeff (H b) n}
    {A : Matrix m n ℂ} (R : ImageAt b (o.pt x) V A)

theorem kernel_of_limit {N : Matrix n n ℂ} {C : GL n ℂ}
    (eq : ∀ s t h, V.P t = GeneralLinearGroup.map η (V.shift s t h) * V.P s)
    (ep : Function.Surjective R.β.mulVec) (ker : (R.β.map η).mulVecLin.ker = R.N.mulVecLin.range)
    (v : Arc b o z x) (nil : IsNilpotent N) (lim : FaceLimit b (o.pt x) V.P N C)
    (D : Matrix n n ℂ) (F : GL n ℂ) (inter : C.val * D = N * F.val) :
    A.mulVecLin.ker = D.mulVecLin.range := by
  let X : ImageAt b (o.pt x) V (0 : Matrix m n ℂ) :=
    ⟨N,C,0,nil,lim,by rw [Matrix.map_zero _ (map_zero _),Matrix.zero_mul],
      by rw [Matrix.map_zero _ (map_zero _),Matrix.zero_mul]⟩
  let L := lim.mark v.approach
  let Q := R.row v * L⁻¹.val
  have kill : Q.map η * N = 0 := by
    have t := X.common_kill v v R eq rfl
    unfold Q
    rw [Matrix.map_mul]
    change (R.row v).map η * (GeneralLinearGroup.map η L⁻¹).val * N = 0
    rw [map_inv];exact t
  have onto : Function.Surjective Q.mulVec := by
    intro a
    obtain ⟨b,rfl⟩ := R.onto v ep a
    refine ⟨L.val *ᵥ b,?_⟩
    unfold Q
    rw [mulVec_mulVec,Matrix.mul_assoc,Units.inv_mul,Matrix.mul_one]
  have r : R.N.rank = N.rank := by
    rw [← R.rank_image eq v]
    exact X.rank_image eq v
  let W : ImageAt b (o.pt x) V (Q.map η * C.val) := ⟨N,C,Q,nil,lim,kill,rfl⟩
  have full : (Q.map η).mulVecLin.ker = N.mulVecLin.range := by
    symm
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rw [LinearMap.range_le_ker_iff,← Matrix.mulVecLin_mul,kill]
      exact LinearMap.ext fun _ => Matrix.zero_mulVec _
    have h := (R.β.map η).mulVecLin.finrank_range_add_finrank_ker
    have k := (Q.map η).mulVecLin.finrank_range_add_finrank_ker
    rw [ker,LinearMap.range_eq_top.mpr (show Function.Surjective (R.β.map η).mulVecLin from
      (Matrix.surjective_mulVec_map_iff _ η).mpr ep)] at h
    rw [LinearMap.range_eq_top.mpr (show Function.Surjective (Q.map η).mulVecLin from
      (Matrix.surjective_mulVec_map_iff _ η).mpr onto)] at k
    exact r.symm.trans (Nat.add_left_cancel (h.trans k.symm))
  have roweq : R.row v = W.row v := by
    change R.row v = R.row v * L⁻¹.val * L.val
    rw [Matrix.mul_assoc,Units.inv_mul,Matrix.mul_one]
  have l := R.cmp v
  rw [roweq] at l
  have basis := nhdsGT_basis_Ioc_of_exists_gt ⟨(1:unitInterval),zero_lt_one⟩
  have := basis.neBot_iff.mpr (fun h => Set.nonempty_Ioc.mpr h)
  have a : A = Q.map η * C.val := tendsto_nhds_unique l (W.cmp v)
  rw [a,mat_ker_mul,full,← mat_range_mul_of_surjective (A := N) (msurj_gl F),← inter,
    mat_range_mul,Submodule.comap_map_eq_of_injective (show Function.Injective C.val.mulVecLin
      from minj_gl C)]

end JSP1045.Prym.Bank.ImageAt
#print axioms JSP1045.Prym.Bank.ImageAt.kernel_of_limit
