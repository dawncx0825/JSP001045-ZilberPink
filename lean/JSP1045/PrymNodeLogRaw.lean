import JSP1045.PrymDivGlobalRaw

/-! A global section of degree one determines a single raw form
regular at every point, before restricting to either of the two opens. -/
noncomputable section
set_option maxHeartbeats 160000
namespace JSP1045.Prym.Graph
open OAI.NumberTheory.Transcendence
variable {T : Type} [TopologicalSpace T] {R : RingSh (TopSite T)}
    {Q : PrelogSh R} (D : DiffSh Q)

theorem global_raw_form (a : D.cdga.cx.globalCx.E 1) :
    ∃ l : D.omega.Raw, ∃ h : ∀ x, D.omega.RegAt x l, globalOne D h = a := by
  let z : (D.piece 1).sheets.Sections := a
  have h := Sheets.global_iff_regAt.mp (D.gen.symm.good.global z.isGlobal)
  refine ⟨_,h,Sheets.Hom.ext (funext fun x => funext fun u => ?_)⟩
  cases u
  exact (D.gen x).apply_symm_apply _

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.global_raw_form
