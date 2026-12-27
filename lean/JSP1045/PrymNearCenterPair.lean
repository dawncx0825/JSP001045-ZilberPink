import JSP1045.PrymNearBridge
/-! Remember both point coordinates in the central
fiber comparison, in order to remove precisely the boundary nodes. -/
noncomputable section
set_option maxHeartbeats 300000
namespace JSP1045.Prym.WholeCover
open AlgebraicGeometry CategoryTheory Scheme
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi
open Near Central

private lemma eval_map_pair {L M : Scheme.{0}} {f : L ⟶ M} {r : M.Raw} {s : L.Raw}
    (h : f.rawMap r = s) (x : L.pt ℂ) : (f.pt x).eval r = x.eval s := by rw [pt.eval_pt,h]

private lemma equiv_root_center {R S : Scheme.{0}} {f : R ⟶ S} {X : SFT R} {Y : SFT S}
    {x : R.pt ℂ} {y : S.pt ℂ} {i : X ⟶ X} {j : Y ⟶ Y}
    {c : SFT.Cart f X Y} (hc : c.Comm c i j) (e : f.pt x = y) (z : X.pt x) :
    c.ptHomeo e (i.an x z) = j.an y (c.ptHomeo e z) :=
  DFunLike.congr_fun (hc.an e) z

variable {K J : Hall} {X : SchFT K.A} {L : X.X.Line} {s h : X.X.Raw}
    {W : BranchSystem L s h X.π} {u : Pass J K} {C : FreeBase (hallChart J) W.ι}
    (F : WholeCover W u C) {b : (Sp (MvPolynomial C.ι J.E)).pt ℂ}
    {y : C.forget.An b} (a : SectionAt (W := W) y)

theorem center_pair (hs : L.Reg s) (D : DoubleCover L (s^2)) :
    ∃ g : (total (X := X) D hs).pt (facePt (W := W) (u := u) (C := C) y.val) ≃ₜ
        fiber (F.proj a) 0,
      ∀ z, g ((switch D hs).an _ z) = F.flipAt a 0 (g z) ∧
        (F.D.p ≫ F.q).pt (g z).val.val.1.val = D.p.pt z.val ∧
        (g z).val.val.1.val.eval F.D.y = z.val.eval D.y := by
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
  rw [← equiv_root_center d q v]
  simp only [Homeomorph.trans_apply,Homeomorph.symm_apply_apply]
  refine ⟨(congrArg (F.axisFiber a 0) (equiv_root_center B.flip e v)).trans (F.fiber_flip a 0 _),?_⟩
  constructor
  · change (F.D.p ≫ F.q).pt (B.a.hom.pt v.val) = D.p.pt (B.c.hom.pt v.val)
    erw [← pt.pt_comp B.a.hom,B.under,pt.pt_comp B.c.hom] <;> rfl
  · change (B.a.hom.pt v.val).eval F.D.y = (B.c.hom.pt v.val).eval D.y
    exact (eval_map_pair B.value v.val).trans (eval_map_pair B.previous.value v.val).symm

end JSP1045.Prym.WholeCover
#print axioms JSP1045.Prym.WholeCover.center_pair
