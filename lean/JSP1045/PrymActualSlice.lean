import JSP1045.PrymActualNode
import JSP1045.PrymNearInverse
import JSP1045.PrymDivWholeFinite
import OAI.NumberTheory.Transcendence.Lefschetz.StiffGeometryProof

/-! Slicing the algebraic base at fixed values of the étale axes. -/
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

open Analytic Betti Filter Topology
def axisTime {α : Type} [Finite α] (C : FreeBase (hallChart J) α) {b : (Sp (MvPolynomial C.ι J.E)).pt ℂ} (x : C.forget.An b) := x.1.eval (Sp.raw C.t)

lemma axis_local (x : C.forget.An b) : HolIsoAt (axisTime C) x := by
  have h := (C.time_chart x.1.support).holIsoAt_an (x := x) (fun _ : Unit => Sp.raw C.t)
    (fun _ => Sp.regAt_raw _ _)
  have e : HolIsoAt (fun f : Unit → ℂ => f ()) (fun _ => axisTime C x) := by
    refine ⟨regAt_apply _,fun v _ => v,RegAt.pi fun _ => regAt_id,.of_forall ?_,.rfl⟩
    exact fun _ => funext fun ⟨⟩ => rfl
  exact e.comp h

lemma clock_eq (x : F.pencil.An b) : F.clock b x = axisTime C (F.toAxis b x) :=
  (pt.eval_pt F.curve.π x.1 (Sp.raw C.t)).symm

def deckAt (b : (Sp (MvPolynomial C.ι J.E)).pt ℂ) : C(F.pencil.An b,F.pencil.An b) :=
  ⟨F.flip.hom.an F.flip_over,F.flip.hom.continuous_an _⟩

lemma deck_axis (x : F.pencil.An b) : F.toAxis b (F.deckAt b x) = F.toAxis b x := by
  apply Subtype.ext
  change F.curve.π.pt (F.flip.hom.pt x.val) = F.curve.π.pt x.val
  rw [← pt.pt_comp,F.flip.over]

lemma deck_invol (b : (Sp (MvPolynomial C.ι J.E)).pt ℂ) : Function.Involutive (F.deckAt b) := by
  intro x
  apply Subtype.ext
  have sq : F.flip.hom ≫ F.flip.hom = 𝟙 _ := F.D.universal.deck_sq
  change F.flip.hom.pt (F.flip.hom.pt x.val) = x.val
  rw [← pt.pt_comp,sq,pt.pt_id]

lemma move_axis {x : F.pencil.An b} (hx : F.clock b x = 0)
    (hs : IsUnit (F.q.rawMap s (F.D.p x.1.support))) : CanMove (F.toAxis b) ∅ x := by
  let := AnalyticMoves.assemblyStep
  have cm : CanMove F.curve.π.pt ∅ x.1 := (F.off_node (F.mem_zero hx) hs).canMove
  have ht : Continuous (F.toAxis b) := F.curve.π.continuous_an _
  refine (CanMove.pullback (i := Subtype.val) (j := Subtype.val) (x := x) (f := F.toAxis b)
    cm continuous_subtype_val (fun _ => rfl)
    (IsEmbedding.of_comp (continuous_subtype_val.prodMk ht) continuous_fst .subtypeVal) ?_).empty
  intro y v he
  exact ⟨⟨y,by change (F.curve.π ≫ C.forget).pt y = b; rw [pt.pt_comp,he,v.prop]⟩,rfl,Subtype.ext he⟩

end JSP1045.Prym.WholeCover
#print axioms JSP1045.Prym.WholeCover.move_axis
#print axioms JSP1045.Prym.WholeCover.axis_local
