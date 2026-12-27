import JSP1045.PrymDivDiskTrack
import JSP1045.PrymActualFiber

/-! Exchange on the one-parameter probe and the anti-invariant space
of the punctured coefficient. -/
noncomputable section
set_option maxHeartbeats 255000
namespace JSP1045.Prym.WholeCover
open AlgebraicGeometry CategoryTheory Scheme SFT
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients
open Analytic Betti Filter _root_.Topology MumfordTate.M Milnor
open scoped unitInterval

variable {K J : Hall} {X : SchFT K.A} {L : X.X.Line} {s h : X.X.Raw}
    {W : BranchSystem L s h X.π} {u : Pass J K}
    {C : FreeBase (hallChart J) W.ι}
    {b : (Sp (MvPolynomial C.ι J.E)).pt ℂ} {y : C.forget.An b}
    (F : WholeCover W u C) (a : SectionAt (W := W) y)
    {P : InteriorCover W u C} (A : Cart (Sp.map C.star.loc.ψ) P.curve F.curve)

variable {x : C.star.U.Pt} {ε : ℝ}
    (hx : (Sp.map C.star.loc.ψ).pt (C.star.U.H.seat x) = (a.j ε).val)
    (ha : A.Comm A P.flip F.flip)

include ha in
theorem disk_deck (v : Near.H (F.proj a) ε) :
    P.tau x (F.diskBetti a A hx v) =
      F.diskBetti a A hx (Near.along (F.exchange a) (F.exchange_proj a) ε v) := by
  apply (Cell.singleS (SFT.anFunctor (C.star.U.H.seat x)) ℚ 1 P.curve).injective
  rw [InteriorCover.tau,Cell.singleS_pullS]
  let m := Cell.singleS (SFT.anFunctor (C.star.U.H.seat x)) ℚ 1 P.curve
  let g : C(P.curve.pt (C.star.U.H.seat x), Near.fiber (F.proj a) ε) :=
    ⟨(A.ptHomeo hx).trans (F.diskFiber a ε),
      ((A.ptHomeo hx).trans (F.diskFiber a ε)).continuous⟩
  let j := ((SFT.anFunctor (C.star.U.H.seat x)).map P.flip).hom
  let k := Near.onLevel (U := {(ε : ℂ)}) (F.exchange a) (F.exchange_proj a)
  have hc : g.comp j = k.comp g := by
    apply ContinuousMap.ext
    intro z
    apply Subtype.ext
    apply Subtype.ext
    refine Prod.ext (Subtype.ext ?_) rfl
    change A.hom.pt (P.flip.hom.pt z.val) = F.flip.hom.pt (A.hom.pt z.val)
    erw [← pt.pt_comp,show P.flip.hom ≫ A.hom = A.hom ≫ F.flip.hom from ha,pt.pt_comp]
  exact (congrArg (pullH ℚ j 1) (m.apply_symm_apply (pullH ℚ g 1 v))).trans
    (((pullH_comp_apply ℚ g j v).symm.trans ((congrArg (fun f => pullH ℚ f 1 v) hc).trans
      (pullH_comp_apply ℚ k g v))).trans (m.apply_symm_apply (pullH ℚ g 1 (pullH ℚ k 1 v))).symm)

include ha in
lemma disk_anti (v : Near.H (F.proj a) ε) :
    F.diskBetti a A hx v ∈ P.anti x ↔
      Near.along (F.exchange a) (F.exchange_proj a) ε v = -v := by
  rw [P.mem_anti,F.disk_deck a A hx ha,← map_neg,(F.diskBetti a A hx).injective.eq_iff]

end JSP1045.Prym.WholeCover
#print axioms JSP1045.Prym.WholeCover.disk_anti
