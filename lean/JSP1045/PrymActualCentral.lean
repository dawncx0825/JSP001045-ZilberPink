import JSP1045.PrymActualFiber
import JSP1045.PrymDivCentralCart

/-! Identification of the central and smooth fibers of the analytic probe
with their algebraic models, compatibly with the deck maps. -/
noncomputable section
set_option maxHeartbeats 300000
namespace JSP1045.Prym.WholeCover
open AlgebraicGeometry CategoryTheory Scheme
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi
open Near Central

private lemma equivariant {R S : Scheme.{0}} {f : R ⟶ S} {X : SFT R} {Y : SFT S}
    {x : R.pt ℂ} {y : S.pt ℂ} {i : X ⟶ X} {j : Y ⟶ Y}
    {c : SFT.Cart f X Y} (hc : c.Comm c i j) (e : f.pt x = y) (z : X.pt x) :
    c.ptHomeo e (i.an x z) = j.an y (c.ptHomeo e z) :=
  DFunLike.congr_fun (hc.an e) z

variable {K J : Hall} {X : SchFT K.A} {L : X.X.Line} {s h : X.X.Raw}
    {W : BranchSystem L s h X.π} {u : Pass J K} {C : FreeBase (hallChart J) W.ι}
    (F : WholeCover W u C) {b : (Sp (MvPolynomial C.ι J.E)).pt ℂ}
    {y : C.forget.An b} (a : SectionAt (W := W) y)

theorem smooth_fiber (P : InteriorCover W u C) (t : ℂ) (x : (Sp C.star.U.A).pt ℂ)
    (e : (Sp.map C.star.loc.ψ).pt x = (a.j t).val) :
    ∃ g : P.curve.pt x ≃ₜ fiber (F.proj a) t,
      ∀ z, g (P.flip.an x z) = F.flipAt a t (g z) := by
  obtain ⟨c,hc⟩ := F.star_cart P
  refine ⟨(c.ptHomeo e).trans (F.axisFiber a t),fun z => ?_⟩
  exact (congrArg (F.axisFiber a t) (equivariant hc e z)).trans (F.fiber_flip a t _)

abbrev facePt (x : (Sp C.Y.A).pt ℂ) := (Sp.map (C.x.ψ.comp u.ψ)).pt x

theorem central_fiber (hs : L.Reg s) (D : DoubleCover L (s^2)) :
    ∃ g : (total (X := X) D hs).pt (facePt (W := W) (u := u) (C := C) y.val) ≃ₜ
        fiber (F.proj a) 0,
      ∀ z, g ((switch D hs).an _ z) = F.flipAt a 0 (g z) := by
  have zt : axisTime C y = 0 := by rw [← a.center]; exact a.right.self_of_nhds
  let r := y.val.toRingHom
  have rt : r C.t = 0 := (Sp.eval_raw y.val C.t).symm.trans zt
  obtain ⟨B⟩ := F.face_cart hs D r rt
  let o := Sp.pt (RingHom.id ℂ)
  have e : (Sp.map r).pt o = (a.j 0).val := by
    rw [a.center,Sp.map_pt]
    simp [r,o]
  have q : (Sp.map (r.comp (C.x.ψ.comp u.ψ))).pt o = facePt (W := W) (u := u) (C := C) y.val := by
    rw [Sp.map_comp,pt.pt_comp,e,a.center]
  have d : B.c.Comm B.c (switch B.E (hs.pull B.b.hom)) (switch D hs) := B.previous.deck
  refine ⟨(B.c.ptHomeo q).symm.trans ((B.a.ptHomeo e).trans (F.axisFiber a 0)),?_⟩
  intro z
  obtain ⟨v,rfl⟩ := (B.c.ptHomeo q).surjective z
  rw [← equivariant d q v]
  simp only [Homeomorph.trans_apply,Homeomorph.symm_apply_apply]
  exact (congrArg (F.axisFiber a 0) (equivariant B.flip e v)).trans (F.fiber_flip a 0 _)

end JSP1045.Prym.WholeCover
#print axioms JSP1045.Prym.WholeCover.central_fiber
#print axioms JSP1045.Prym.WholeCover.smooth_fiber
