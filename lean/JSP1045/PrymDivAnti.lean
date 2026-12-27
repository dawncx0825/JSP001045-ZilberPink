import JSP1045.PrymDivDeck
import JSP1045.PrymVanAnti

/-! The kernel of the vanishing-cycle boundary in degree two
identifies with the actual anti-invariant classes in degree one. -/
noncomputable section
set_option maxHeartbeats 360000
namespace JSP1045.Prym.InteriorCover
open AlgebraicGeometry CategoryTheory Scheme Set Filter
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems MumfordTate.M Betti
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients
open scoped unitInterval

variable {K J : Hall} {X : SchFT K.A} {L : X.X.Line} {s h : X.X.Raw}
    {W : BranchSystem L s h X.π} {u : Pass J K} {C : FreeBase (hallChart J) W.ι}
    (P : InteriorCover W u C)



open Vanishing Curves

abbrev anti (x : C.star.U.Pt) := LinearMap.ker (P.tau x + 1)

lemma mem_anti {x : C.star.U.Pt} {y : P.betti x} :
    y ∈ P.anti x ↔ P.tau x y = -y := by
  change P.tau x y + y = 0 ↔ _
  exact eq_neg_iff_add_eq_zero.symm

namespace Comparison

variable {P} {Y : SchFT ℂ} {«σ» : K.A →+* ℂ}
    {b : SFT.Cart (Sp.map «σ») Y X} {D : W.system}
    {B : Type} [TopologicalSpace B] [T2Space B] {e : (W.ι → ℂ) ≃ₜ B × ℂ}
    [Smooth X.π] [IsProper X.π] [IsLocallyNoetherian X.X]
    {x : C.star.U.Pt} (M : P.Comparison D)
    {a : (W.packet b D e).good}
    (ha : P.proj.pt (C.star.U.H.seat x) = W.atParam e («σ» := «σ») a.val)




lemma ambient (b : SFT.Cart (Sp.map «σ») Y X) (D : W.system)
    (e : (W.ι → ℂ) ≃ₜ B × ℂ) : (packetDeck b D e).Ambient :=
  DoubleCover.ambient W.w X.π (Sp.pt «σ») D e (W.packet b D e)
    (fun _ => rfl) (W.fiber_slc b D e)

def bridge (ha : P.proj.pt (C.star.U.H.seat x) = W.atParam e («σ» := «σ») a.val) :
    kernel (W.packet b D e) a ≃ₗ[ℚ] P.anti x := by
  let h := ambient b D e
  let f := M.identify (a := a) ha
  refine {
    toFun := fun v => ⟨f (h.lift a v), (P.mem_anti).mpr ?_⟩
    invFun := fun y => toKernel _ a (f.symm y.val)
    left_inv := fun v => ?_
    right_inv := fun y => Subtype.ext ?_
    map_add' := fun v w => Subtype.ext ?_
    map_smul' := fun c v => Subtype.ext ?_ }
  · exact (M.equivariant (a := a) ha _).trans
      ((congrArg f (h.lift_anti v)).trans (map_neg f _))
  · exact (congrArg f (map_add (h.lift a) v w)).trans (map_add f _ _)
  · exact (congrArg f (map_smul (h.lift a) c v)).trans (map_smul f _ _)
  · simp only [LinearEquiv.symm_apply_apply,h.lift_toKernel]
  · have he : (packetDeck b D e).star a (f.symm y.val) = -f.symm y.val := by
      apply f.injective
      rw [map_neg,← show P.tau x (f (f.symm y.val)) = _ from
        M.equivariant (a := a) ha (f.symm y.val),LinearEquiv.apply_symm_apply]
      exact P.mem_anti.mp y.prop
    exact (congrArg f (h.toKernel_lift _ he)).trans (f.apply_symm_apply _)

include ha in
lemma bridge_track [StiffGeometry] (q : Path x x) (r : Path a a)
    (hr : ∀ t, P.proj.pt (C.star.U.H.seat (q t)) = W.atParam e («σ» := «σ») (r t).val)
    (v : kernel (W.packet b D e) a) :
    P.stiff.tr ℚ 1 (.mk q) (M.bridge (a := a) ha v).val =
      (M.bridge (a := a) ha (action (.mk r) v)).val :=
  (M.track (a := a) ha q r hr _).trans
    (congrArg (M.identify (a := a) ha) ((ambient b D e).lift_action r v).symm)

end Comparison
end JSP1045.Prym.InteriorCover
#print axioms JSP1045.Prym.InteriorCover.Comparison.bridge_track
