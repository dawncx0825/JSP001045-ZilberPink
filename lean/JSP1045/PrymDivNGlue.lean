import JSP1045.PrymDivLowGlue
import JSP1045.PrymDivRawSplit
import OAI.NumberTheory.Transcendence.Geo.Topos.GodExact

/-! Global derived representative with explicit local primitives for
a two-open cover. The construction can be used before base change. -/
noncomputable section
set_option maxHeartbeats 165000
namespace JSP1045.Prym.Graph
open Function TopologicalSpace
open OAI.NumberTheory.Transcendence
variable {T : Type} [TopologicalSpace T] {R : RingSh (TopSite T)}
    {Q : PrelogSh R} {D : DiffSh Q} {U V : Opens T}

theorem glue_N (A : CxSh (TopSite T)) (lo : A.IsGE 0) (h : U ⊔ V = ⊤)
    (u : (A.sectionCx (part U)).E 1) (v : (A.sectionCx (part V)).E 1)
    (f : (A.sectionCx (part (U ⊓ V))).E 0)
    (hu : (A.sectionCx (part U)).Cycle u) (hv : (A.sectionCx (part V)).Cycle v)
    (hf : (A.res (left U V)).f 1 u - (A.res (right U V)).f 1 v =
      (A.sectionCx (part (U ⊓ V))).d rfl f) :
    ∃ (z : A.Rsections.E 1) (p : (A.cochains (part U)).E 0)
      (q : (A.cochains (part V)).E 0),
      A.Rsections.Cycle z ∧
      (A.cochains (part U)).d rfl p =
        (A.intoCochains (part U)).f 1 u - (A.god.globalRes (part U)).f 1 z ∧
      (A.cochains (part V)).d rfl q =
        (A.intoCochains (part V)).f 1 v - (A.god.globalRes (part V)).f 1 z ∧
      (A.god.res (left U V)).f 0 p - (A.god.res (right U V)).f 0 q =
        (A.intoCochains (part (U ⊓ V))).f 0 f := by
  refine glue (A.cart_excision _ _ _ _ (open_excises h))
    (lo.cochains _) _ _ _ (hu.map _) (hv.map _) ?_
  rw [Cx.Hom.comm,← hf,map_sub]
  rfl

def zeroPart (D : DiffSh Q) {f : R.Raw} (hf : R.RegOn U f) :
    (D.cdga.cx.sectionCx (part U)).E 0 :=
  (D.piece 0).sheets.mkSec _ (D.base.good (Sheets.RegOn.good hf))

theorem diff_part {f : R.Raw} {u v : D.omega.Raw}
    (hu : D.omega.RegOn U u) (hv : D.omega.RegOn V v)
    (hf : R.RegOn (U ⊓ V : Opens T) f)
    (dif : ∀ x ∈ (U ⊓ V : Opens T), u x - v x = (D.stalk x).dx (f x)) :
    (D.cdga.cx.res (left U V)).f 1 (onPart D hu) -
      (D.cdga.cx.res (right U V)).f 1 (onPart D hv) =
      (D.cdga.cx.sectionCx (part (U ⊓ V))).d rfl (zeroPart D hf) := by
  apply CxSh.section_ext
  intro x hx
  change D.gen x (u x) - D.gen x (v x) = _
  rw [← map_sub,dif x hx.down]
  exact GA.Piece.ext ((D.stalk x).d_of (f x)).symm

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.glue_N
#print axioms JSP1045.Prym.Graph.diff_part
