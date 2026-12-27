import JSP1045.LightGeneric
import JSP1045.AbelianSpan
import JSP1045.TorusSpan
import JSP1045.BettiFrame
import JSP1045.MarkedAssembly

/-! Comparison for every complex semiabelian variety, using the Hodge
structure of its marked logarithm. -/
noncomputable section
namespace JSP1045
open AlgebraicGeometry Set OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.GeometricPeriods
open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.AG

variable {G : AGp (Sp ℂ)} (d : G.SemiData)

theorem subgroup_periods : (BettiFrame.data d).HasSubPeriods d := by
  intro H hc _ L hh he _
  exact ⟨_,BettiFrame.subPeriods d L (torus_span d H hc L hh he) (abelian_span d H hc L hh he)⟩

def markRank : Points d → ℕ := (BettiFrame.data d).homology.pointRank d

theorem markRank_bounded (U : Set (Points d)) : BddAbove (markRank d '' U) :=
  (BettiFrame.data d).homology.rank_bounded d U

attribute [local instance] Light.generic

theorem marked_covers (Y : Set (Points d)) : HasMarkedCovers d (markRank d) Y :=
  (BettiFrame.data d).hasMarkedCovers d (BettiFrame.rationalPeriods d) (subgroup_periods d) Y

theorem coset_rank_gain {W U : Set (Points d)}
    (hu : ZI U) (cu : ZC U) (hw : ZI W) (cw : ZC W) (sub : W ⊆ U) :
    cosetDim d U + rankSup (markRank d) W ≤ cosetDim d W + rankSup (markRank d) U :=
  (marked_covers d U).gain subset_rfl hu cu sub hw cw

theorem maximal_mark_optimal {W Y : Set (Points d)} (cy : ZC Y)
    (hm : Maximal (Atypical (torsionCoset d) Y) W) :
    OptimalFor (rankAmplitude (markRank d)) Y W :=
  (marked_covers d Y).maximal_rank_amplitude cy hm

end JSP1045
