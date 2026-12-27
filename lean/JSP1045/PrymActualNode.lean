import JSP1045.PrymGermChart
import JSP1045.PrymDivWholeNode
import JSP1045.PrymVanPoints
import JSP1045.PrymNearProduct

/-! Nodal charts on the family cut out by the fixed axes of the étale base. -/
noncomputable section
set_option maxHeartbeats 200000
namespace JSP1045.Prym.WholeCover
open AlgebraicGeometry CategoryTheory Scheme
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi

variable {K J : Hall} {X : Scheme.{0}} {π : X ⟶ Sp K.A}
    {L : X.Line} {s h : X.Raw} {W : BranchSystem L s h π} {u : Pass J K}
    {C : FreeBase (hallChart J) W.ι} (F : WholeCover W u C)
    {b : (Sp (MvPolynomial C.ι J.E)).pt ℂ}

abbrev pencil := F.curve.π ≫ C.forget
abbrev toAxis (b : (Sp (MvPolynomial C.ι J.E)).pt ℂ) :=
  F.curve.π.an (s := b) (π' := C.forget) rfl

def clock (b : (Sp (MvPolynomial C.ι J.E)).pt ℂ) : C(F.pencil.An b,ℂ) :=
  ⟨fun x => x.1.eval (F.curve.π.spCoord C.t),continuous_iff_continuousAt.mpr fun _ =>
    (pt.continuousAt_eval (F.curve.π.regAt_spCoord _ _)).comp continuousAt_subtype_val⟩

lemma mem_zero {x : F.pencil.An b} (hx : F.clock b x = 0) :
    C.t ∈ (F.curve.π x.1.support).asIdeal := by
  by_contra ht
  have hu := (Sp.raw_unit_iff _ _).mpr ht
  exact (x.1.eval_ne_zero_iff _).mpr (hu.map (F.curve.π.mapOs x.1.support)) hx

lemma flip_over : F.flip.hom ≫ F.pencil = F.pencil := by
  rw [pencil,← Category.assoc,F.flip.over]

theorem actual_chart [Smooth π] (hd : ∀ x, π.rdim x = 1)
    {x : F.pencil.An b} (hx : F.clock b x = 0)
    (hs : ¬ IsUnit (F.q.rawMap s (F.D.p x.1.support))) :
    ∃ e : OpenPartialHomeomorph (F.pencil.An b) (ℂ × ℂ), x ∈ e.source ∧ e x = 0 ∧
      ∀ z ∈ e.source, F.clock b z = (e z).1 * (e z).2 ∧ F.flip.hom.an F.flip_over z ∈ e.source ∧
        e (F.flip.hom.an F.flip_over z) = (e z).swap := by
  have ht := F.mem_zero hx
  obtain ⟨n⟩ := F.frame hd ht hs
  have ny := mt (F.D.universal.toRoot.unit_iff x.1.support).mp
    (Quad.quad_sing (v := F.param _) (h := F.q.rawMap h _) (F.time_zero ht) hs)
  have hy := (x.1.eval_eq_zero_iff F.D.y).mpr ny
  have fixed : F.flip.hom.pt x.1 = x.1 := by
    have h := F.D.universal.pt_deck x.1
    apply F.D.universal.pt_ext _ _ h.1
    exact h.2.trans ((congrArg Neg.neg hy).trans ((neg_zero : -(0 : ℂ) = 0).trans hy.symm))
  exact node_chart F.flip_over F.D.universal.deck_sq x fixed n.ra n.rb n.rc n.na n.nb n.uc
    n.chart n.eqn n.da n.db n.dc

theorem actual_ball [Smooth π] (hd : ∀ x, π.rdim x = 1)
    {x : F.pencil.An b} (hx : F.clock b x = 0)
    (hs : ¬ IsUnit (F.q.rawMap s (F.D.p x.1.support))) : Near.HasBall (F.clock b) x := by
  obtain ⟨e,he,h0,q⟩ := F.actual_chart hd hx hs
  exact Near.hasBall_of_product e he h0 fun z hz => (q z hz).1

end JSP1045.Prym.WholeCover
#print axioms JSP1045.Prym.WholeCover.actual_chart
#print axioms JSP1045.Prym.WholeCover.actual_ball
