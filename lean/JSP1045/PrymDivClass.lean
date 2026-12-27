import JSP1045.PrymDivNGlue
import OAI.NumberTheory.Transcendence.Geo.Log.FormDegree

/-! Explicit representative of an ordinary degree-one Čech class.
The zero-cochains serve to transport coordinates at marked endpoints. -/
noncomputable section
set_option maxHeartbeats 175000
namespace JSP1045.Prym.Graph
open Function TopologicalSpace
open OAI.NumberTheory.Transcendence
variable {T : Type} [TopologicalSpace T] {R : RingSh (TopSite T)}
    {Q : PrelogSh R} {D : DiffSh Q} {U V : Opens T}

structure LocalLift (D : DiffSh Q) (U : Opens T) (u : D.omega.Raw)
    (z : D.cdga.cx.Rsections.E 1) where
  regular : D.omega.RegOn U u
  p : (D.cdga.cx.cochains (part U)).E 0
  eqn : (D.cdga.cx.cochains (part U)).d rfl p =
    (D.cdga.cx.intoCochains (part U)).f 1 (onPart D regular) -
      (D.cdga.cx.god.globalRes (part U)).f 1 z

structure Patched (D : DiffSh Q) (U V : Opens T) (u v : D.omega.Raw) (f : R.Raw) where
  z : D.cdga.cx.Rsections.E 1
  cycle : D.cdga.cx.Rsections.Cycle z
  l : LocalLift D U u z
  r : LocalLift D V v z
  reg : R.RegOn (U ⊓ V : Opens T) f
  sub : (D.cdga.cx.god.res (left U V)).f 0 l.p -
      (D.cdga.cx.god.res (right U V)).f 0 r.p =
    (D.cdga.cx.intoCochains (part (U ⊓ V))).f 0 (zeroPart D reg)

theorem cycle_part (low : ∀ x, Subsingleton ((D.stalk x).cdga.Piece 2))
    {u : D.omega.Raw} (hu : D.omega.RegOn U u) :
    (D.cdga.cx.sectionCx (part U)).Cycle (onPart D hu) := by
  apply (Cx.cycle_iff (show (1 : ℤ) + 1 = 2 from rfl) _).2
  exact CxSh.section_ext (fun x _ => (low x).elim _ _)

theorem patched (h : U ⊔ V = ⊤) (low : ∀ x, Subsingleton ((D.stalk x).cdga.Piece 2))
    {u v : D.omega.Raw} {f : R.Raw}
    (hu : D.omega.RegOn U u) (hv : D.omega.RegOn V v)
    (hf : R.RegOn (U ⊓ V : Opens T) f)
    (dif : ∀ x ∈ (U ⊓ V : Opens T), u x - v x = (D.stalk x).dx (f x)) :
    Nonempty (Patched D U V u v f) := by
  obtain ⟨z,p,q,hz,hp,hq,e⟩ := glue_N D.cdga.cx D.isGE h _ _ _
    (cycle_part low hu) (cycle_part low hv) (diff_part hu hv hf dif)
  exact ⟨⟨z,hz,⟨hu,p,hp⟩,⟨hv,q,hq⟩,hf,e⟩⟩

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.patched
