import JSP1045.PrymDivClass

/-! Pulling back the primitive of a Čech representative to a chart
contained in one of its two windows. -/
noncomputable section
set_option maxHeartbeats 160000
namespace JSP1045.Prym.Graph
open Function TopologicalSpace
open OAI.NumberTheory.Transcendence
variable {S T : Site} {A : CxSh S} {B : CxSh T} {U : Sh S}

theorem pull_local (u : A.Arrow B) (k : Sh.Piece u.base U (Sh.const T Unit))
    (z : A.Rsections.E 1) (p : (A.cochains U).E 0) (a : (A.sectionCx U).E 1)
    (h : (A.cochains U).d rfl p = (A.intoCochains U).f 1 a - (A.god.globalRes U).f 1 z) :
    B.Rsections.d (show (0 : ℤ) + 1 = 1 from rfl) ((u.onCochains k).f 0 p) =
      B.intoRsections.f 1 ((u.onSection k).f 1 a) - u.rg.f 1 z := by
  rw [Cx.Hom.comm,h,map_sub]
  exact congrArg (· - u.rg.f 1 z)
    (congrArg (fun f => Cx.Hom.f f 1 a) (u.intoCochains k).symm)

theorem pull_diff {V W : Sh S} (u : A.Arrow B)
    (k : Sh.Piece u.base W (Sh.const T Unit)) (l : W.Hom U) (r : W.Hom V)
    (p : (A.cochains U).E 0) (q : (A.cochains V).E 0) (a : (A.sectionCx W).E 0)
    (h : (A.god.res l).f 0 p - (A.god.res r).f 0 q = (A.intoCochains W).f 0 a) :
    (u.onCochains (k.post l)).f 0 p - (u.onCochains (k.post r)).f 0 q =
      B.intoRsections.f 0 ((u.onSection k).f 0 a) := by
  change (u.onCochains k).f 0 ((A.god.res l).f 0 p) -
    (u.onCochains k).f 0 ((A.god.res r).f 0 q) = _
  rw [← map_sub,h]
  exact congrArg (fun f => Cx.Hom.f f 0 a) (u.intoCochains k).symm

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.pull_local
#print axioms JSP1045.Prym.Graph.pull_diff
