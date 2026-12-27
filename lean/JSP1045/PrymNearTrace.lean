import JSP1045.PrymNearReflect
import JSP1045.PrymNearRelativePath

/-! The map on the zero time slice of the moving cut to the path probe
of the original open marked curve. -/
noncomputable section
set_option maxHeartbeats 330000
namespace JSP1045.Prym.MarkedSmoothing
open AlgebraicGeometry CategoryTheory Scheme Function Set
open OAI.NumberTheory.Transcendence Cell PeriodBounds.MarkedSystems Betti
open OAI.AlgebraicGeometry.ZilberPink Jacobi
open Central Near WholeCover
open scoped unitInterval

variable {K : Hall} {X : SNC K.A} {ι : Type} {z : ι → (SFT.base (Sp K.A) ⟶ X.U)}
    {N : ℕ} (Z : MarkedSmoothing X z N) (F : WholeCover Z.W Z.u Z.C)
    (E : Z.Split)
    {J : Ribbon Z.C.forget.pt (Near.time Z.C)} (W : Windows F.curve.π.pt F.flip.hom.pt J)

theorem central_trace {B : Type} [TopologicalSpace B] {u v : B}
    (f : C(B,(Sp Z.B.A).pt ℂ)) (γ : Path u v)
    (eq : ∀ i, Z.pointBase (J.j (i,0)) = f (γ i)) (del : W.Deletes (Z.retained F)) :
    ∃ j : C(fiber W.r 0,traceSpace (total (X := Z.Z.U) E Z.reg) f γ),
      ∀ x, (j x).val.2 = W.b x.val ∧ Z.Reflects F E (W.loc x.val) (j x).val.1 := by
  let g : C(fiber W.r 0,F.curve.X.pt ℂ) := W.loc.comp (subVal _)
  have e (x : fiber W.r 0) : F.curve.π.pt (g x) = J.j (W.b x.val,0) := by
    exact (Ribbon.section_eq _ _ _ x.val).trans (congrArg (fun w => J.j (W.b x.val,w)) (show W.r x.val = 0 from x.prop))
  have ht (x : fiber W.r 0) : Near.time Z.C (F.curve.π.pt (g x)) = 0 := by
    rw [e]
    exact J.right _ (by simp [J.pos])
  obtain ⟨k,hk⟩ := Z.reflects_lift F E g ht (fun x => del.open_part x x.prop)
  have l (x : fiber W.r 0) : (total (X := Z.Z.U) E Z.reg).π.pt (k x) =
      f (γ (W.b x.val)) := by rw [Z.reflects_base F E (hk x),e,eq]
  refine ⟨⟨fun x => ⟨(k x,W.b x.val),l x⟩,?_⟩,fun x => ⟨rfl,hk x⟩⟩
  exact (k.continuous.prodMk (W.b.continuous.comp continuous_subtype_val)).subtype_mk _

end JSP1045.Prym.MarkedSmoothing
#print axioms JSP1045.Prym.MarkedSmoothing.central_trace
