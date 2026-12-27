import JSP1045.PrymDivResolveLog
import JSP1045.PrymDivLocalPull

/-! On the open normalization, the first member of the cover is the
entire affine curve. Its restriction is therefore a single global
ordinary form. These restrictions generate absolute cohomology. -/
noncomputable section
set_option maxHeartbeats 81000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open OAI.NumberTheory.Transcendence LogSch LogFam Geo Cx
lemma qiso_raw {X Y : DiffSpace} (f : X ⟶ Y) (h : (DiffSpace.derived.map f).Qiso) :
    f.forms.cx.rg.Qiso := h

attribute [local irreducible] CxSh.god CxSh.Arrow.rg
  CxSh.Arrow.onSection CxSh.intoRsections Cx.Hom.H Cx.H

theorem cohom_primitive {A B : Cx} (f : A ⟶ₖ B) {z : A.E 1} (hz : A.Cycle z)
    {p : B.E 0} {a : B.E 1} (h : B.d rfl p = a - f.f 1 z) :
    B.Cycle a ∧ B.cl a = f.H 1 (A.cl z) := by
  have bd : B.Bdry (a - f.f 1 z) :=
    (bdry_iff (show (0 : ℤ) + 1 = 1 from rfl) _).mpr ⟨p,h⟩
  have ha : B.Cycle a := by simpa only [sub_add_cancel] using bd.cycle.add (hz.map f)
  rw [Cx.Hom.H_cl _ hz]
  exact ⟨ha,(cl_eq_cl ha (hz.map f)).mpr bd⟩

variable {K : Type} [Field K] (P : SNC K)
abbrev leftOpen := P.j.hom.opensRange
abbrev leftArrow : P.family.diff.cdga.cx.Arrow (od P.U).cdga.cx :=
  P.logJ.space.forms.cx

def leftPiece : Sh.Piece (leftArrow P).base (part (leftOpen P))
    (Sh.const (TopSite P.U.X) Unit) :=
  Sh.Piece.chart ⟨fun x _ => ⟨show P.j.hom x ∈ leftOpen P from ⟨x,rfl⟩⟩,
    fun _ _ _ => TopSite.over_good (leftArrow P).base (leftOpen P) _⟩

def onOpen {l : (logOmega P).Raw} (h : (logOmega P).RegOn (leftOpen P) l) :
    (od P.U).cdga.cx.globalCx.E 1 :=
  ((leftArrow P).onSection (leftPiece P)).f 1 (onPart P.family.diff h)

theorem onOpen_log {V : Opens P.bar.X}
    {l r : (logOmega P).Raw} {f : P.bar.X.Raw} (Q : Patched P.family.diff (leftOpen P) V l r f) :
    let a := (od P.U).cdga.cx.intoRsections.f 1 (onOpen P Q.l.regular)
    (od P.U).cdga.cx.Rsections.Cycle a ∧
    (od P.U).cdga.cx.Rsections.cl a =
      (leftArrow P).rg.H 1 (P.family.diff.cdga.cx.Rsections.cl Q.z) :=
  cohom_primitive (leftArrow P).rg Q.cycle
    (pull_local (leftArrow P) (leftPiece P) _ _ _ Q.l.eqn)

theorem onOpen_double {l : (logOmega P).Raw} (h : (logOmega P).RegOn (leftOpen P) l) :
    onOpen P (h.add h) = onOpen P h + onOpen P h := by
  unfold onOpen
  rw [← map_add]
  apply congrArg
  apply CxSh.section_ext
  intro x _
  change P.family.diff.gen x (l x + l x) = P.family.diff.gen x (l x) + P.family.diff.gen x (l x)
  rw [map_add]

attribute [local irreducible] DiffSpace.derived Cx.Hom.Qiso
lemma open_class [HodgeComparison] [CharZero K] : (leftArrow P).rg.Qiso := by
  exact qiso_raw P.logJ.space (LogOpen_qiso (K := K) (op P))

attribute [local semireducible] Cx.Hom.Qiso
theorem open_generates [DivisorFacts] [HodgeComparison] [CharZero K] {V : Opens P.bar.X}
    (ha : IsAffineOpen (leftOpen P)) (hv : IsAffineOpen V)
    (hw : IsAffineOpen (leftOpen P ⊓ V)) (v : (od P.U).cdga.cx.Rsections.H 1) :
    ∃ w : CechPair P (leftOpen P) V,
      (od P.U).cdga.cx.Rsections.cl ((od P.U).cdga.cx.intoRsections.f 1 (onOpen P w.left)) = v + v := by
  obtain ⟨c,hc⟩ := (open_class P 1).2 v
  obtain ⟨w,l,r,Q,h,_,e⟩ := resolve_log P ha hv hw c
  have T := onOpen_log P Q
  have eq : onOpen P w.left = onOpen P Q.l.regular + onOpen P Q.l.regular := by
    exact (congrArg (fun u : {w : (logOmega P).Raw // (logOmega P).RegOn (leftOpen P) w} =>
      onOpen P u.2) (show (⟨w.l,w.left⟩ : {w : (logOmega P).Raw // (logOmega P).RegOn (leftOpen P) w})
        = ⟨l+l,Q.l.regular.add Q.l.regular⟩ from Subtype.ext h)).trans (onOpen_double P Q.l.regular)
  refine ⟨w,?_⟩
  dsimp only at T
  rw [eq,map_add,cl_add T.1 T.1,T.2,e]
  exact congrArg₂ (· + ·) hc hc

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.open_generates

