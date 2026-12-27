import JSP1045.PrymDivResolveCx
import JSP1045.PrymDivClass
import OAI.NumberTheory.Transcendence.Geo.QC.Affine
import OAI.NumberTheory.Transcendence.Geo.Log.Admissible

/-! Recover explicit Čech representatives of any degree-one dR class
on a cover by two affine opens. -/
noncomputable section
set_option maxHeartbeats 160000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Function TopologicalSpace
open OAI.NumberTheory.Transcendence
variable {T : Type} [TopologicalSpace T] {R : RingSh (TopSite T)}
    {Q : PrelogSh R} (D : DiffSh Q)

theorem get_zero (U : Opens T) (u : (D.cdga.cx.sectionCx (part U)).E 0) :
    ∃ a : R.Raw, ∃ ra : R.RegOn U a, zeroPart D ra = u := by
  let t : (D.piece 0).sheets.Sec U := u
  obtain ⟨a,ra,ha⟩ := Sheets.Good.exists_extend
    (a := R.sheets) (D.base.symm.good t.good)
  refine ⟨a,ra,Sheets.Hom.ext (funext fun x => funext fun hx => ?_)⟩
  change D.base x (a x) = t x hx
  rw [ha x hx]
  exact (D.base x).apply_symm_apply _

theorem resolve_raw {U V : Opens T} (u : (D.cdga.cx.intoCochains (part U)).Qiso)
    (v : (D.cdga.cx.intoCochains (part V)).Qiso)
    (w : (D.cdga.cx.intoCochains (part (U ⊓ V))).Qiso)
    (z : D.cdga.cx.Rsections.E 1) (hz : D.cdga.cx.Rsections.Cycle z) :
    ∃ (l r : D.omega.Raw) (g : R.Raw) (P : Patched D U V l r g),
      P.z = z ∧ ∀ x ∈ (U ⊓ V : Opens T), l x - r x = (D.stalk x).dx (g x) := by
  obtain ⟨a,b,f,p,q,hf,hp,hq,he⟩ := resolve_parts _ D.isGE u v w z hz
  obtain ⟨l,hl,rfl⟩ := get_part D U a
  obtain ⟨r,hr,rfl⟩ := get_part D V b
  obtain ⟨g,hg,rfl⟩ := get_zero D (U ⊓ V) f
  refine ⟨l,r,g,⟨z,hz,⟨hl,p,hp⟩,⟨hr,q,hq⟩,hg,he⟩,rfl,?_⟩
  intro x hx
  apply (D.gen x).injective
  rw [map_sub]
  exact (congrArg ((D.cdga.cx.sectionEval (part (U ⊓ V)) x ⟨hx⟩).f 1) hf.symm).trans
    ((D.stalk x).diff_base (g x))

theorem affine_qiso {S : LogSch} (X : LogFam S) (h : X.Admissible)
    {U : Opens X.X} (a : IsAffineOpen U) :
    (X.diff.cdga.cx.intoCochains (part U)).Qiso :=
  X.diff.cdga.cx.intoCochains_qiso_affine ⟨0,X.diff.isGE⟩
    (fun i => ⟨(X.diff.piece i).action,h.piece_qc i⟩) a

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.resolve_raw
#print axioms JSP1045.Prym.Graph.affine_qiso
