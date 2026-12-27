import JSP1045.PrymNearTrace
import JSP1045.PrymNearView
import JSP1045.PrymNearEndAxis

/-! Trace restrictions at an endpoint of a path agree with the
canonical open comparison at that parameter. -/
noncomputable section
set_option maxHeartbeats 370000
namespace JSP1045.Prym.MarkedSmoothing
open AlgebraicGeometry CategoryTheory Scheme Function Set
open OAI.NumberTheory.Transcendence Cell PeriodBounds.MarkedSystems Betti
open OAI.AlgebraicGeometry.ZilberPink Jacobi
open Central Near WholeCover
open scoped unitInterval

variable {K : Hall} {X : SNC K.A} {ι : Type} {z : ι → (SFT.base (Sp K.A) ⟶ X.U)}
    {N : ℕ} (Z : MarkedSmoothing X z N) (F : WholeCover Z.W Z.u Z.C)
    (E : Z.Split)
    {b : (Sp (MvPolynomial Z.C.ι Z.J.E)).pt ℂ} {y : Z.C.forget.An b}
    (a : SectionAt (W := Z.W) y)

lemma view_at (w : (Sp Z.B.A).pt ℂ) (e : Z.pointAt y = w) :
    ∃ g : (total (X := Z.Z.U) E Z.reg).pt w ≃ₜ punct (F.proj a) (Z.deleted F a),
      ∀ v, (g ((switch E Z.reg).an _ v)).val = F.exchange a (g v).val ∧
        Z.Reflects F E (F.above a (g v).val) v.val := by
  subst w
  exact Z.reflected_view F a E

variable {J : Ribbon Z.C.forget.pt (Near.time Z.C)}
    (W : Windows F.curve.π.pt F.flip.hom.pt J)
    {B : Type} [TopologicalSpace B] {u v : B}
    (f : C(B,(Sp Z.B.A).pt ℂ)) (γ : Path u v)
    (j : C(fiber W.r 0,traceSpace (total (X := Z.Z.U) E Z.reg) f γ))
    (hj : ∀ x, (j x).val.2 = W.b x.val ∧ Z.Reflects F E (W.loc x.val) (j x).val.1)

include hj in
theorem trace_end (i : I) (w : B) (e : γ i = w)
    (g : (total (X := Z.Z.U) E Z.reg).pt (f w) ≃ₜ punct (F.proj a) (Z.deleted F a))
    (hg : ∀ v, Z.Reflects F E (F.above a (g v).val) v.val)
    (P : Corners (F.proj a) (F.exchange a) (Z.deleted F a) (F.singular a))
    (l : C(P.A,W.Z)) (hov : ∀ x, W.r (l x) = P.clock x)
    (loc : ∀ x, W.loc (l x) = F.above a x.val) (hb : ∀ x, W.b (l x) = i) :
    j.comp (onLevel (U := {0}) l hov) =
      (enter (total (X := Z.Z.U) E Z.reg) f γ i e).comp ((fromView g).comp P.toPunct) := by
  apply ContinuousMap.ext
  intro x
  let t := onLevel (U := {0}) l hov x
  refine Subtype.ext (Prod.ext ?_ ((hj t).1.trans (hb x.val)))
  have q := hg (g.symm (P.toPunct x))
  rw [g.apply_symm_apply] at q
  have m : W.loc t.val = F.above a (P.toPunct x).val := loc x.val
  have s := (hj t).2
  rw [m] at s
  exact Z.reflects_unique F E s q

end JSP1045.Prym.MarkedSmoothing
#print axioms JSP1045.Prym.MarkedSmoothing.trace_end
