import JSP1045.PrymNodeSquare

/-! Compatibility of both trivializations with the actual Cartesian
diagram, on the punctured and central curves respectively. -/
noncomputable section
set_option maxHeartbeats 245000
namespace JSP1045.Prym.WholeCover
open AlgebraicGeometry CategoryTheory Scheme Filter Topology
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems Analytic
open OAI.AlgebraicGeometry.ZilberPink Jacobi
variable {K J : Hall} {X : SchFT K.A} {L : X.X.Line} {s h : X.X.Raw}
    {W : BranchSystem L s h X.π} {u : Pass J K} {C : FreeBase (hallChart J) W.ι}
    (F : WholeCover W u C) {P Y : Scheme.{0}} {a : P ⟶ X.X}
    {j : Y ⟶ F.D.Y} {p : Y ⟶ P}
    {v : X.X.Raw} {y : Y.Raw}

lemma realize_root (sq : j ≫ F.D.p ≫ F.q = p ≫ a) (ey : j.rawMap F.D.y = y)
    (z : Y.pt ℂ) : (j.pt z).eval (F.scaledRoot v) = z.eval (p.rawMap (a.rawMap v) * y) := by
  rw [pt.eval_pt,scaledRoot,map_mul,ey]
  have e := congrArg (fun f : Y ⟶ X.X => f.rawMap v) sq
  simp only [Hom.comp_rawMap,RingHom.comp_apply] at e
  rw [e]

lemma realize_section (x : F.D.Y.pt ℂ) (z : P.pt ℂ)
    (e : a.pt z = (F.D.p ≫ F.q).pt x) (v : X.X.Raw) :
    z.eval (a.rawMap v * a.rawMap s) = (F.q.pt (F.D.p.pt x)).eval (v*s) := by
  rw [← map_mul,← pt.eval_pt,e,pt.pt_comp]

theorem realize_square (x : F.D.Y.pt ℂ) (z : P.pt ℂ)
    (e : a.pt z = (F.D.p ≫ F.q).pt x) (v : X.X.Raw) (hx : F.totalTime x = 0) :
    (x.eval (F.scaledRoot v))^2 = (z.eval (a.rawMap v * a.rawMap s))^2 := by
  rw [F.realize_section x z e v,F.scaled_square v hx]

lemma realize_regular {z : P.pt ℂ} {x : F.D.Y.pt ℂ}
    (e : a.pt z = (F.D.p ≫ F.q).pt x)
    (hv : (L⁻¹).RegAt (F.q (F.D.p x.support)) v) :
    ((a.lineMap L)⁻¹).RegAt z.support (a.rawMap v) := by
  have t : (L⁻¹).RegAt (a z.support) v := by
    change (L⁻¹).RegAt (a.pt z).support v
    rw [e]
    exact hv
  simpa only [map_inv] using t.pull a z.support

end JSP1045.Prym.WholeCover
#print axioms JSP1045.Prym.WholeCover.realize_root
#print axioms JSP1045.Prym.WholeCover.realize_square
