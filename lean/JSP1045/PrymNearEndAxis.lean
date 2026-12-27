import JSP1045.PrymNearBoundary
import JSP1045.PrymNearEndChart

/-! The analytic time section at an endpoint of a ribbon and the
description of its graph inside the total space. -/
noncomputable section
set_option maxHeartbeats 250000
namespace JSP1045.Prym.WholeCover
open AlgebraicGeometry CategoryTheory Scheme Function Set Filter Topology Metric
open OAI.NumberTheory.Transcendence Cell PeriodBounds.MarkedSystems Betti
open OAI.AlgebraicGeometry.ZilberPink Jacobi
open Central Near
open scoped unitInterval

variable {K J : Hall} {X : Scheme.{0}} {π : X ⟶ Sp K.A}
    {L : X.Line} {s h : X.Raw} {W : BranchSystem L s h π} {u : Pass J K}
    {C : FreeBase (hallChart J) W.ι} (F : WholeCover W u C)
    (R : Ribbon C.forget.pt (Near.time C)) (i : I)

def seat : C.forget.An (R.q i) := ⟨R.j (i,0),R.axis _⟩

def slice : SectionAt (W := W) (seat R i) where
  j := ⟨fun z => ⟨R.j (i,z),R.axis _⟩,
    (R.j.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  center := rfl
  left := by
    filter_upwards [(continuous_subtype_val.tendsto (seat R i)).eventually (R.left i)] with y hy
    exact Subtype.ext (hy i y.prop)
  right := by
    filter_upwards [ball_mem_nhds (0 : ℂ) R.pos] with z hz
    exact R.right (i,z) (mem_ball_zero_iff.mp hz)

variable {b : (Sp (MvPolynomial C.ι J.E)).pt ℂ} {y : C.forget.An b} (a : SectionAt (W := W) y)

def above : C(F.disk a,F.curve.X.pt ℂ) :=
  ⟨fun x => x.val.1.val,continuous_subtype_val.comp continuous_subtype_val.fst⟩

lemma above_eq (v : F.disk a) : F.curve.π.pt (F.above a v) = (a.j (F.proj a v)).val :=
  congrArg Subtype.val v.prop

lemma endpoint : Endpoint F.curve.π.pt F.flip.hom.pt R i
    (F.proj (slice R i)) (F.exchange (slice R i)) (F.above (slice R i)) := by
  refine ⟨?_,F.above_eq _,?_,fun _ => rfl,fun _ => rfl⟩
  · exact (IsEmbedding.subtypeVal.prodMap IsEmbedding.id).comp IsEmbedding.subtypeVal
  intro z w hz
  have m : F.pencil.pt z = R.q i := by rw [pencil,pt.pt_comp,hz];exact R.axis _
  exact ⟨⟨(⟨z,m⟩,w),Subtype.ext hz⟩,rfl,rfl⟩

end JSP1045.Prym.WholeCover
#print axioms JSP1045.Prym.WholeCover.endpoint
