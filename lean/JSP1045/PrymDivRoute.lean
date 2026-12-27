import JSP1045.PrymDivAnti

/-! Every monodromy operator of the vanishing family can be realized on
the chosen interior with a prescribed homotopy class in the Legendre factor. -/
noncomputable section
set_option maxHeartbeats 580000
namespace JSP1045.Prym.InteriorCover
open AlgebraicGeometry CategoryTheory Scheme Set Filter
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems MumfordTate.M
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients FlagGeneration.CurveDetection

variable {K J : Hall} {X : SchFT K.A} {L : X.X.Line} {s h : X.X.Raw}
    {W : BranchSystem L s h X.π} {u : Pass J K} {C : FreeBase (hallChart J) W.ι}
    (P : InteriorCover W u C) {Y : SchFT ℂ} {σ : K.A →+* ℂ}
    (b : SFT.Cart (Sp.map σ) Y X) (D : W.system)
    {B : Type} [TopologicalSpace B] [T2Space B] (e : (W.ι → ℂ) ≃ₜ B × ℂ)
    {x : C.star.U.Pt} (hx : x.toRingHom.comp P.baseRing = σ)


open Curves Vanishing Betti
variable [Smooth X.π] [IsProper X.π] [IsLocallyNoetherian X.X] [StiffGeometry]

omit [StiffGeometry] in
lemma origin_eq : P.proj.pt (C.star.U.H.seat x) =
    W.atParam e («σ» := «σ») (P.atParam b D e hx).val := by
  rw [P.proj_params,hx,P.atParam_val,BranchSystem.atParam,e.symm_apply_apply]

theorem respond (l : Pass C.star.U.H (LegendreFamily.line J.E).H)
    (hl : l.ψ ((LegendreFamily.line J.E).X ()) = C.time) :
    ∃ j : kernel (W.packet b D e) (P.atParam b D e hx) ≃ₗ[ℚ] P.anti x,
      ∀ (p : Path (l.pt x) (l.pt x))
        (t : πpath (P.atParam b D e hx) (P.atParam b D e hx)),
        ∃ q : Path x x, FixedBase C.origin q ∧ (q.map l.pt.continuous).Homotopic p ∧
          ∀ v, P.stiff.tr ℚ 1 (.mk q) (j v).val = (j (action t v)).val := by
  obtain ⟨M⟩ := P.compare D
  let a := P.atParam b D e hx
  have ha := P.origin_eq b D e hx
  refine ⟨M.bridge (a := a) ha,?_⟩
  intro p t
  have h := P.synchronize (B := B × ℂ) (x := x) b D e hx l hl p
  induction t with | mk t =>
    obtain ⟨q,r,f,m,k,z⟩ := h t
    refine ⟨q,f,m,fun v => ?_⟩
    rw [← Path.Homotopic.Quotient.eq.mpr k]
    exact M.bridge_track (b := b) (e := e) (a := a) ha q r z v

end JSP1045.Prym.InteriorCover
#print axioms JSP1045.Prym.InteriorCover.respond
