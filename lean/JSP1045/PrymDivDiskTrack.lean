import JSP1045.PrymDivDiskTrace

/-! The interior H¹ transport is conjugate to the smoothing transport
on each sufficiently small positive circle. -/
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

variable {x : C.star.U.Pt} (γ : Path x x) {ε : ℝ}
    (hx : (Sp.map C.star.loc.ψ).pt (C.star.U.H.seat x) = (a.j ε).val)
    (hr : ∀ i, (Sp.map C.star.loc.ψ).pt (C.star.U.H.seat (γ i)) = (a.j (spin ε i)).val)

include hr in
lemma diskTrack [StiffGeometry] {v w : Near.H (F.proj a) ε} (tr : Near.Track (F.proj a) ε v w) :
    P.stiff.tr ℚ 1 (.mk γ) (F.diskBetti a A hx v) = F.diskBetti a A hx w := by
  obtain ⟨r,h0,h1⟩ := tr
  let f := C.star.U.H.seat.comp γ.toContinuousMap
  let B := F.traceMap a A γ hr
  let t := (Cell.singleS (SFT.anOver _ ⋙ SpaceOver.probe f) ℚ 1 P.curve).symm
    (pullH ℚ B 1 r)
  have ev (i : I) (ei : γ i = x) (hi : spin ε i = ε)
      (k : C(Near.fiber (F.proj a) ε,Near.probe (F.proj a) ε))
      (hk : ∀ z, (k z).val = (z.val,i)) :
      (Cell.single P.curve).evS (SFT.anOver _) ℚ 1 f i (congrArg C.star.U.H.seat ei) t =
        F.diskBetti a A hx (pullH ℚ k 1 r) := by
    apply (Cell.singleS (SFT.anFunctor (C.star.U.H.seat x)) ℚ 1 P.curve).injective
    rw [Cell.evS_def,Cell.singleS_natS]
    let l := Cell.singleS (SFT.anOver _ ⋙ SpaceOver.probe f) ℚ 1 P.curve
    let m := Cell.singleS (SFT.anFunctor (C.star.U.H.seat x)) ℚ 1 P.curve
    let g : C(P.curve.pt (C.star.U.H.seat x), Near.fiber (F.proj a) ε) :=
      ⟨(A.ptHomeo hx).trans (F.diskFiber a ε),
        ((A.ptHomeo hx).trans (F.diskFiber a ε)).continuous⟩
    let j := (SpaceOver.ev f i (congrArg C.star.U.H.seat ei)).app
      ((SFT.anOver _).obj P.curve)
    have eq : B.comp j.hom = k.comp g := by
      apply ContinuousMap.ext
      intro z
      apply Subtype.ext
      refine Eq.trans ?_ (hk (g z)).symm
      exact Prod.ext (Subtype.ext (Prod.ext rfl hi)) rfl
    exact (congrArg (pullH ℚ j.hom 1) (l.apply_symm_apply (pullH ℚ B 1 r))).trans
      (((pullH_comp_apply ℚ B j.hom r).symm.trans
        ((congrArg (fun w => pullH ℚ w 1 r) eq).trans (pullH_comp_apply ℚ k g r))).trans
        (m.apply_symm_apply (pullH ℚ g 1 (pullH ℚ k 1 r))).symm)
  have e0 := ev 0 γ.source spin_zero (Near.start _ _) (fun _ => rfl)
  have e1 := ev 1 γ.target spin_one (Near.finish _ _) (fun _ => rfl)
  rw [h0] at e0
  rw [h1] at e1
  rw [← e0,← e1]
  exact P.stiff.trPath_path _ _ _ _

end JSP1045.Prym.WholeCover
#print axioms JSP1045.Prym.WholeCover.diskTrack
