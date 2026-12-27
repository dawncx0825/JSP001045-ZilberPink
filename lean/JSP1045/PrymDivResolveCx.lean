import JSP1045.PrymDivResolve
import JSP1045.PrymDivNGlue

/-! Any degree-one cocycle is represented by two actual forms and a
function on the overlap if the covering computes derived sections. -/
noncomputable section
set_option maxHeartbeats 145000
namespace JSP1045.Prym.Graph
open Function TopologicalSpace
open OAI.NumberTheory.Transcendence
variable {T : Type} [TopologicalSpace T] (A : CxSh (TopSite T)) {U V : Opens T}

theorem resolve_parts (lo : A.IsGE 0) (u : (A.intoCochains (part U)).Qiso)
    (v : (A.intoCochains (part V)).Qiso)
    (w : (A.intoCochains (part (U ⊓ V))).Qiso)
    (z : A.Rsections.E 1) (hz : A.Rsections.Cycle z) :
    ∃ (a : (A.sectionCx (part U)).E 1) (b : (A.sectionCx (part V)).E 1)
      (f : (A.sectionCx (part (U ⊓ V))).E 0) (p : (A.cochains (part U)).E 0)
      (q : (A.cochains (part V)).E 0),
      (A.sectionCx (part (U ⊓ V))).d rfl f =
        (A.res (left U V)).f 1 a - (A.res (right U V)).f 1 b ∧
      (A.cochains (part U)).d rfl p =
        (A.intoCochains (part U)).f 1 a - (A.god.globalRes (part U)).f 1 z ∧
      (A.cochains (part V)).d rfl q =
        (A.intoCochains (part V)).f 1 b - (A.god.globalRes (part V)).f 1 z ∧
      (A.god.res (left U V)).f 0 p - (A.god.res (right U V)).f 0 q =
        (A.intoCochains (part (U ⊓ V))).f 0 f := by
  obtain ⟨a,p,ha,hp⟩ := resolve u _ (hz.map (A.god.globalRes (part U)))
  obtain ⟨b,q,hb,hq⟩ := resolve v _ (hz.map (A.god.globalRes (part V)))
  obtain ⟨f,hf,he⟩ := resolve_zero w (lo.cochains _) _
    ((ha.map (A.res (left U V))).sub (hb.map (A.res (right U V))))
    ((A.god.res (left U V)).f 0 p - (A.god.res (right U V)).f 0 q) (by
      rw [map_sub,Cx.Hom.comm,Cx.Hom.comm,hp,hq,map_sub,map_sub,sub_sub_sub_comm,
        show (A.god.res (left U V)).f (0+1) ((A.god.globalRes (part U)).f 1 z) =
          (A.god.res (right U V)).f (0+1) ((A.god.globalRes (part V)).f 1 z) from rfl,
        sub_self,sub_zero,map_sub]
      rfl)
  exact ⟨a,b,f,p,q,hf,hp,hq,he.symm⟩

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.resolve_parts
