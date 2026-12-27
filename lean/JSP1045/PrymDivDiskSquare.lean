import JSP1045.PrymDivDiskTrack

/-! Square-zero logarithm on the anti-invariant H¹, in every basis of
the arithmetic system. -/
noncomputable section
set_option maxHeartbeats 185000
namespace JSP1045.Prym.WholeCover
open AlgebraicGeometry CategoryTheory Scheme SFT
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients
open Analytic Betti Filter _root_.Topology MumfordTate.M Milnor Matrix
open scoped unitInterval

variable {n : Type} [DecidableEq n] [Fintype n]

lemma square_matrix {D W : Type} [AddCommGroup D] [Module ℚ D]
    [AddCommGroup W] [Module ℚ W] (A : Matrix n n ℚ) (T : D →ₗ[ℚ] D)
    (e : D ≃ₗ[ℚ] W) (d : (n → ℚ) →ₗ[ℚ] W) (hd : Function.Injective d)
    (h : ∀ x, e (T (e.symm (d x))) = d (A *ᵥ x))
    (ht : (T - LinearMap.id).comp (T - LinearMap.id) = 0) :
    (A - 1)^2 = 0 := by
  have m (x : n → ℚ) : (T - LinearMap.id : D →ₗ[ℚ] D) (e.symm (d x)) = e.symm (d ((A-1) *ᵥ x)) := by
    rw [LinearMap.sub_apply,LinearMap.id_apply,sub_mulVec,one_mulVec,map_sub,map_sub,
      ← h,e.symm_apply_apply]
  have z (x : n → ℚ) : ((A-1)^2) *ᵥ x = 0 := by
    have q := LinearMap.congr_fun ht (e.symm (d x))
    rw [LinearMap.comp_apply,m,m,LinearMap.zero_apply] at q
    rw [sq,← mulVec_mulVec]
    exact hd (e.symm.injective (by rw [q,map_zero,map_zero]))
  exact ext_of_mulVec_single (fun i => by rw [z,zero_mulVec])

lemma square_inv {T : GL n ℂ} (h : (T⁻¹.val - 1)^2 = 0) :
    (T.val - 1)^2 = 0 := by
  have e : T.val - 1 = -(T.val * (T⁻¹.val - 1)) := by
    rw [mul_sub,Units.mul_inv,mul_one,neg_sub]
  have c : Commute T.val (T⁻¹.val - 1) :=
    (show Commute T.val T⁻¹.val from Units.mul_inv T |>.trans (Units.inv_mul T).symm).sub_right
      (Commute.one_right _)
  rw [e,neg_sq,c.mul_pow,h,mul_zero]


variable {K J : Hall} {X : SchFT K.A} {L : X.X.Line} {s h : X.X.Raw}
    {W : BranchSystem L s h X.π} {u : Pass J K}
    {C : FreeBase (hallChart J) W.ι}
    {b : (Sp (MvPolynomial C.ι J.E)).pt ℂ} {y : C.forget.An b}
    (F : WholeCover W u C) (a : SectionAt (W := W) y)
    {P : InteriorCover W u C} (A : Cart (Sp.map C.star.loc.ψ) P.curve F.curve)
    {V : Coeff C.star.U.H n} [StiffGeometry]

include A in
lemma disk_square {x : C.star.U.H.Mark} (γ : Path (C.star.U.H.loc x) (C.star.U.H.loc x))
    {ε : ℝ} (hr : ∀ i, (Sp.map C.star.loc.ψ).pt (C.star.U.H.seat (γ i)) =
      (a.j (spin ε i)).val)
    (mv : MinusAction C.star.U.H P.curve P.flip V.toArithmeticSystem)
    (T : Near.H (F.proj a) ε →ₗ[ℚ] Near.H (F.proj a) ε)
    (tr : Near.Transport (F.proj a) ε T)
    (sq : (T - LinearMap.id).comp (T - LinearMap.id) = 0) :
    ((V.betti x x (.mk γ)).val - 1)^2 = 0 := by
  have hx := hr 0
  rw [γ.source,spin_zero] at hx
  obtain ⟨d,rep⟩ := mv P.stiff x
  let f := (LinearMap.ker (P.tau (C.star.U.H.loc x) + 1)).subtype.comp d.toLinearMap
  have hi : Function.Injective f := fun _ _ e => d.injective (Subtype.ext e)
  let e := F.diskBetti a A hx
  refine square_matrix _ T e f hi (fun w => ?_) sq
  have q := F.diskTrack a A γ hx hr ((tr _ _).mpr (rfl : T (e.symm (f w)) = _))
  change P.stiff.tr ℚ 1 (.mk γ) (e (e.symm (f w))) = e _ at q
  rw [LinearEquiv.apply_symm_apply] at q
  exact q.symm.trans (rep γ w)

end JSP1045.Prym.WholeCover
#print axioms JSP1045.Prym.WholeCover.disk_square
