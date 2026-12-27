import JSP1045.PrymDivWindowOpen
import OAI.NumberTheory.Transcendence.MixedTate.AV.XPairForm
import JSP1045.PrymDivZeroForm
import JSP1045.AffineDetect

/-! Two sorts of exact forms. A primitive supported on the first
window detects a marked point. A primitive supported on the second
window gives zero in the relative target. -/
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 145000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Function TopologicalSpace Opposite
open OAI.NumberTheory.Transcendence LogSch LogFam Geo Cell

variable {K : Type} [Field K] (P : SNC K)
    {U V : Opens P.bar.X} {f : P.bar.X.Raw}

def anchorPair (reg : P.bar.X.𝒪.RegOn U f) (V : Opens P.bar.X) :
    CechPair P U V where
  l := fun x => (P.family.diff.stalk x).dx (f x) + (P.family.diff.stalk x).dx (f x)
  r := 0
  f := f
  left := fun {_} hx => (P.family.diff.map_dx.regAt (reg hx)).add
    (P.family.diff.map_dx.regAt (reg hx))
  right := fun {x} _ => (logOmega P).regAt_zero x
  reg := fun {_} hx => reg hx.1
  glued x _ := by simp

lemma onOpen_zero (h : (logOmega P).RegOn (leftOpen P) 0) :
    onOpen P h = 0 := by
  unfold onOpen
  rw [← map_zero (((leftArrow P).onSection (leftPiece P)).f 1)]
  apply congrArg
  apply CxSh.section_ext
  intro x _
  change P.family.diff.gen x 0 = 0
  exact map_zero _

theorem node_target [HodgeComparison] {D : SchFT K} (j : D ⟶ P.U)
    (reg : P.bar.X.𝒪.RegOn V f) :
    pairForm j 1 (onOpen P (nodePair P reg (leftOpen P)).left) 0 = 0 := by
  erw [onOpen_zero P (nodePair P reg (leftOpen P)).left, pairForm_zero]

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.anchorPair
#print axioms JSP1045.Prym.Graph.node_target
end
