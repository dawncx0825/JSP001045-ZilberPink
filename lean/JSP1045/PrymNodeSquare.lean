import JSP1045.PrymNodeFrameRatio
import JSP1045.PrymNeckOnSheet

/-! The actual cover equation gives a sheet choice on the central
curve. Multiplication by the same unit trivializes both sections. -/
noncomputable section
set_option maxHeartbeats 230000
namespace JSP1045.Prym.WholeCover
open AlgebraicGeometry CategoryTheory Scheme Filter Topology
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems Analytic
open OAI.AlgebraicGeometry.ZilberPink Jacobi
variable {K J : Hall} {X : SchFT K.A} {L : X.X.Line} {s h : X.X.Raw}
    {W : BranchSystem L s h X.π} {u : Pass J K} {C : FreeBase (hallChart J) W.ι}
    (F : WholeCover W u C) {x : F.D.Y.pt ℂ}

def scaledRoot (v : X.X.Raw) : F.D.Y.Raw :=
  F.D.p.rawMap (F.q.rawMap v) * F.D.y

lemma scaled_regular {v : X.X.Raw}
    (hv : (L⁻¹).RegAt (F.q (F.D.p x.support)) v) :
    F.D.Y.RegAt x.support (F.scaledRoot v) := by
  have e := (hv.pull F.q _).pull F.D.p x.support
  apply LineBundle.RegAt.scheme
  simpa [scaledRoot] using e.mul (F.D.universal.reg x.support)

lemma root_at_zero (hx : F.totalTime x = 0) :
    (x.eval F.D.y)^2 = ((F.q.pt (F.D.p.pt x)).eval s)^2 := by
  have e : x.eval (F.D.p.rawMap (F.p.spCoord C.t)) = 0 := by
    change x.eval (F.D.p.rawMap (F.p.rawMap (Sp.raw C.t))) = 0
    change x.eval ((F.D.p.rawMap.comp F.p.rawMap) (Sp.raw C.t)) = 0
    rw [← Hom.comp_rawMap,← pt.eval_pt]
    exact hx
  rw [← map_pow,F.D.universal.sq]
  simp only [FreeBase.family,Node.disc,map_sub,map_mul,map_pow,pt.eval_pt,e,zero_mul,
    sub_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]

theorem scaled_square (v : X.X.Raw) (hx : F.totalTime x = 0) :
    (x.eval (F.scaledRoot v))^2 = ((F.q.pt (F.D.p.pt x)).eval (v*s))^2 := by
  rw [scaledRoot,map_mul,mul_pow,F.root_at_zero hx,map_mul,mul_pow]
  simp only [pt.eval_pt]

theorem scaled_ne_zero {v : X.X.Raw} (hv : IsUnit v)
    (hx : F.totalTime x = 0) (ns : ¬ F.nodalPoint x) :
    x.eval (F.scaledRoot v) ≠ 0 := by
  have e : (F.q.pt (F.D.p.pt x)).eval s ≠ 0 := by
    rw [pt.eval_pt,pt.eval_ne_zero_iff]
    exact not_not.mp ns
  have t := (hv.map (F.q.pt (F.D.p.pt x)).eval).ne_zero
  intro z
  have d := F.scaled_square v hx
  rw [z,map_mul,zero_pow (by decide : 2 ≠ 0)] at d
  exact pow_ne_zero 2 (mul_ne_zero t e) d.symm

end JSP1045.Prym.WholeCover
#print axioms JSP1045.Prym.WholeCover.scaled_square
#print axioms JSP1045.Prym.WholeCover.scaled_regular
