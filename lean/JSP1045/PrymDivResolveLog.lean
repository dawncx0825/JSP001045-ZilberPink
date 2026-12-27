import JSP1045.PrymDivResolveRaw
import JSP1045.PrymDivPatchFamily

/-! Every logarithmic dR class on the compactified curve admits an
explicit two-window representative. We double the two differentials
so the transition is the primitive used in the smoothing. -/
noncomputable section
set_option maxHeartbeats 170000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Function TopologicalSpace
open OAI.NumberTheory.Transcendence LogSch LogFam Geo

variable {K : Type} [Field K] [DivisorFacts] (P : SNC K)
  {U V : Opens P.bar.X}

theorem resolve_log (hu : IsAffineOpen U) (hv : IsAffineOpen V) (hw : IsAffineOpen (U ⊓ V))
    (c : P.family.diff.cdga.cx.Rsections.H 1) :
    ∃ (w : CechPair P U V) (l r : (logOmega P).Raw)
      (Q : Patched P.family.diff U V l r w.f),
      w.l = l + l ∧ w.r = r + r ∧ P.family.diff.cdga.cx.Rsections.cl Q.z = c := by
  have ha : P.family.Admissible := Or.inr P.boundary.vb
  obtain ⟨z,hz,e⟩ := Cx.cl_surj c
  obtain ⟨l,r,g,Q,hq,hg⟩ := resolve_raw P.family.diff
    (affine_qiso P.family ha hu) (affine_qiso P.family ha hv)
    (affine_qiso P.family ha hw) z hz
  have he (x) (hx : x ∈ (U ⊓ V : Opens P.bar.X)) :
      (l + l) x - (r + r) x =
      (P.family.diff.stalk x).dx (g x) + (P.family.diff.stalk x).dx (g x) := by
    rw [Pi.add_apply, Pi.add_apply,add_sub_add_comm,hg x hx]
  exact ⟨⟨l+l,r+r,g,Q.l.regular.add Q.l.regular,Q.r.regular.add Q.r.regular,Q.reg,he⟩,
    l,r,Q,rfl,rfl,(congrArg P.family.diff.cdga.cx.Rsections.cl hq).trans e⟩

def nodePair {f : P.bar.X.Raw} (reg : P.bar.X.𝒪.RegOn V f) (U : Opens P.bar.X) :
    CechPair P U V where
  l := 0
  r := fun x => -((P.family.diff.stalk x).dx (f x) + (P.family.diff.stalk x).dx (f x))
  f := f
  left := fun {x} _ => (logOmega P).regAt_zero x
  right := fun {_} hx => ((P.family.diff.map_dx.regAt (reg hx)).add
    (P.family.diff.map_dx.regAt (reg hx))).neg
  reg := fun {_} hx => reg hx.2
  glued x _ := by simp

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.resolve_log
#print axioms JSP1045.Prym.Graph.nodePair
