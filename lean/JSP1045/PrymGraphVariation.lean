import JSP1045.PrymGraphDisplay

/-! The central invariant-cycle subspace belongs to the domain of
the relative comparison, even after removing marked nodes. -/
noncomputable section
set_option maxHeartbeats 270000
namespace JSP1045.Prym.Near
open Matrix Function OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems
local notation "L" => ℚ_[2]
local notation "ρ" => algebraMap ℚ L
variable {m k : Type} [DecidableEq m] [Fintype m] [Fintype k] [DecidableEq k]

lemma map_diff (R : Matrix m m ℚ) :
    (R - 1).map ρ = R.map ρ - 1 := by
  ext a b
  simp only [Matrix.map_apply,Matrix.sub_apply,Matrix.one_apply,_root_.map_sub]
  split <;> simp

theorem compare_diff {C : Matrix m k ℚ} {R : Matrix m m ℚ} {P : Matrix k k ℚ}
    (h : C.map ρ * (1 + P.map ρ) = R.map ρ * C.map ρ) :
    C * P = (R - 1) * C := by
  apply Matrix.map_injective (ρ).injective
  dsimp only
  rw [Matrix.map_mul,Matrix.map_mul,map_diff,Matrix.sub_mul,Matrix.one_mul,← h,
    Matrix.mul_add,Matrix.mul_one,add_sub_cancel_left]

theorem compare_sq {C : Matrix m k ℚ} {R : Matrix m m ℚ} {P : Matrix k k ℚ}
    (inj : Injective C.mulVec) (h : C * P = (R - 1) * C) (sq : (R - 1) * (R - 1) = 0) :
    P * P = 0 := by
  apply mat_cancel_left inj
  rw [← Matrix.mul_assoc,h,Matrix.mul_assoc,h,← Matrix.mul_assoc,sq,Matrix.zero_mul,Matrix.mul_zero]

end JSP1045.Prym.Near

namespace JSP1045.Prym.Central
open AlgebraicGeometry CategoryTheory Function Set Matrix Filter _root_.Topology
open OAI.NumberTheory.Transcendence Betti Cell Groups
open Near Near.Corners Near.Corners.Comparison

variable {M : Type} [TopologicalSpace M] [T2Space M] {p : C(M,ℂ)} {d : C(M,M)}
    {P N : Set M} {V : Set ℂ} {ε : ℝ} {C : Corners p d P N}
    (hd : Involutive d) (e : ∀ x, p (d x) = p x)
    {m n : Type} [Fintype m] [Fintype n]
    {S : Scheme.{0}} {Y : SFT S} {U : Y.X.Line} {b : Y.X.Raw}
    (E : DoubleCover U (b^2)) (hb : U.Reg b) (y : S.pt ℂ)
    (h : (total E hb).pt y ≃ₜ punct p P)
    (deck' : ∀ z, (h ((switch E hb).an y z)).val = d (h z).val)
    (θ : (n → ℚ) ≃ₗ[ℚ] (pair (glue E hb)).HB y ℚ 1)


include hd deck' in
theorem kernel_read (B : C.Comparison V ε) (ex : B.S.range = B.delta.ker)
    (x : minusSpace d e ε) (hx : B.logMinus e x = 0) :
    ∃ w, B.Rel x.val (moved E hb y h (θ w)) := by
  have hx' : x.val ∈ B.S.range := by
    rw [ex]
    exact congrArg Subtype.val hx
  obtain ⟨z,hz⟩ := hx'
  have hx₀ : x.val ∈ B.Q := hz ▸ B.source_mem z
  obtain ⟨_,im⟩ := moved_spec E hb y h (C.switch hd e) (fun z => Subtype.ext (deck' z))
  obtain ⟨w,hw⟩ := (im _).mpr (B.read_anti hd e ⟨x,hx₀⟩)
  refine ⟨θ.symm w,?_⟩
  rw [θ.apply_symm_apply,B.rel_iff hd e]
  exact ⟨hx₀,hw.symm⟩

end JSP1045.Prym.Central
#print axioms JSP1045.Prym.Near.compare_sq
#print axioms JSP1045.Prym.Central.kernel_read
