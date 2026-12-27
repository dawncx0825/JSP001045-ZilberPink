import JSP1045.PrymBankPath

/-! Move a ray through a continuous family in a possibly unmarked
ambient ring. A single marking at the moving endpoint suffices. -/
noncomputable section
set_option maxHeartbeats 210000
namespace JSP1045.Prym
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Tangent
open scoped unitInterval
variable [Current] {H : Hall} {A W : Type} [CommRing A] [CommRing W]
    {e : Edge A W} {n : Type} [DecidableEq n] [Fintype n]
    {x : A →+* ℂ} {u v : W →+* ℂ} {a b : Ray e.A}

theorem sail_square (π : H.A →+* W) (V : ArithmeticSystem 2 H n)
    (h : e.Runs a x u) (k : e.Runs b x v) {s t : H.Mark}
    (i : u.comp π = H.eval s) (j : v.comp π = H.eval t)
    (p : Path s t) (r : I → Ray e.A) (r0 : r 0 = a) (r1 : r 1 = b)
    (fam : e.Family r)
    (above : ∀ l, ∃ w, e.Runs (r l) x w ∧ w.comp π = H.eval (p l)) :
    V.tr s t (send π i j (e.up h k (.refl _))) = 1 := by
  choose w c f using above
  have cont : Continuous w := by
    apply e.loc_cont
    exact (fam.cont.comp (continuous_id.prodMk (continuous_const (y := (1:I))))).congr
      (fun l => (c l).finish)
  let q : Path u v := {
    toFun := w
    continuous_toFun := cont
    source' := e.loc_ext ((c 0).finish.symm.trans (by rw [r0,h.finish]))
    target' := e.loc_ext ((c 1).finish.symm.trans (by rw [r1,k.finish]))
  }
  have eq : e.up h k (.refl _) = Tangent.sail q := by
    rw [← Tangent.sail_refl]
    exact e.up_sail _ _ _ q r r0 r1 c fam
  refine Eq.trans ?_ (V.tr_sail _ _ (.mk p))
  apply congrArg (V.tr _ _)
  rw [eq]
  exact (send_sail π i j q ((p.map H.loc.continuous).map (forget H).continuous) f).trans
    (sail_forget H (p.map H.loc.continuous))

end JSP1045.Prym
#print axioms JSP1045.Prym.sail_square
