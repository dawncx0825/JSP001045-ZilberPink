import OAI.NumberTheory.Transcendence.Deep.CDGASh.Cx
import JSP1045.PrymDivOpenSplit
import OAI.NumberTheory.Transcendence.Geo.Log.FormsSh
import OAI.NumberTheory.Transcendence.Geo.Log.Wedge
import OAI.NumberTheory.Transcendence.Geo.ModSh.Top

/-! Convert the two-open splitting into a statement on the raw
module of regular differential forms, with stalkwise identities. -/
noncomputable section
set_option maxHeartbeats 180000
namespace JSP1045.Prym.Graph
open Function TopologicalSpace
open OAI.NumberTheory.Transcendence
variable {T : Type} [TopologicalSpace T] {R : RingSh (TopSite T)}
    {Q : PrelogSh R} (D : DiffSh Q)

def onPart {U : Opens T} {w : D.omega.Raw} (h : D.omega.RegOn U w) :
    (D.cdga.cx.sectionCx (part U)).E 1 :=
  (D.piece 1).sheets.mkSec _ (D.gen.good (Sheets.RegOn.good h))

theorem get_part (U : Opens T) (u : (D.cdga.cx.sectionCx (part U)).E 1) :
    ∃ a : D.omega.Raw, ∃ ra : D.omega.RegOn U a, onPart D ra = u := by
  let t : (D.piece 1).sheets.Sec U := u
  obtain ⟨a,ra,ha⟩ := Sheets.Good.exists_extend
    (a := D.omega.sheets) (D.gen.symm.good t.good)
  refine ⟨a,ra,Sheets.Hom.ext (funext fun x => funext fun hx => ?_)⟩
  change D.gen x (a x) = t x hx
  rw [ha x hx]
  exact (D.gen x).apply_symm_apply _

theorem raw_split {U V : Opens T} (h : U ⊔ V = ⊤)
    (van : Subsingleton ((D.cdga.cx.cut 1).cx.Rsections.H 2))
    (low : ∀ x, Subsingleton ((D.stalk x).cdga.Piece 2))
    (w : D.omega.Raw) (hw : D.omega.RegOn (U ⊓ V : Opens T) w) :
    ∃ u v : D.omega.Raw, D.omega.RegOn U u ∧ D.omega.RegOn V v ∧
      ∀ x ∈ (U ⊓ V : Opens T), u x - v x = w x := by
  have cyc : (D.cdga.cx.sectionCx (part (U ⊓ V))).Cycle (onPart D hw) := by
    apply (Cx.cycle_iff (show (1 : ℤ) + 1 = 2 from rfl) _).2
    exact CxSh.section_ext (fun x _ => (low x).elim _ _)
  obtain ⟨u,v,_,_,e⟩ := closed_split D.cdga.cx h van _ cyc
  obtain ⟨a,ra,rfl⟩ := get_part D U u
  obtain ⟨b,rb,rfl⟩ := get_part D V v
  refine ⟨a,b,ra,rb,fun x hx => (D.gen x).injective ?_⟩
  rw [map_sub]
  exact congrArg ((D.cdga.cx.sectionEval (part (U ⊓ V)) x ⟨hx⟩).f 1) e

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.raw_split
