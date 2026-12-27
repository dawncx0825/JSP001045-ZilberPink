import JSP1045.PinkGrowthReal
import OAI.AlgebraicGeometry.ZilberPink.Pink.DomainSlices
import OAI.AlgebraicGeometry.ZilberPink.Pink.PureSeed
import OAI.AlgebraicGeometry.ZilberPink.Pink.CartanDatum

/-! The real generator of the Deligne circle gives both the complex direction
and the infinitesimal identities for the Cartan metric. -/
noncomputable section
namespace JSP1045.PinkGrowth
open OAI.AlgebraicGeometry.ZilberPink.Pink
open OAI.NumberTheory.Transcendence Groups Matrix DirectSum
open QGrp Hodge
attribute [local instance 100] LieRing.ofAssociativeRing

variable {G : QGrp} {h : Hodge G}

lemma lieCc_br (G : QGrp) (x y : G.lie) :
    G.lieCc ⁅x,y⁆ = ⁅G.lieCc x,G.lieCc y⁆ := by
  apply Subtype.ext
  change twist cc (x.val*y.val - y.val*x.val) =
    twist cc x.val * twist cc y.val - twist cc y.val * twist cc x.val
  rw [twist_sub,twist_matrix_mul,twist_matrix_mul]

lemma generator (s : h.PureWeights) :
    ∃ x : RealLie G, ∀ i (v : G.lie), v ∈ h.adj.piece i →
      ⁅v,x.val⁆ = (-Complex.I * (i.1 : ℂ)) • v := by
  let f := h.hom.comp onFlag
  have hf : Regular f := h.regular.comp (regular_id.prodMk regular_const)
  let a := (-Complex.I) • cocharLie f hf
  have act (i) (v : G.lie) (p : v ∈ h.adj.piece i) :
      ⁅v,a⁆ = (-Complex.I * (i.1 : ℂ)) • v := by
    have m : v ∈ cocharWeight (G.ad.comp f) (-i.1) := by
      apply mem_cocharWeight.mpr
      intro t
      change G.ad (h (onFlag t)) v = _
      rw [h.adj_mem_piece.mp p,DeligneAction.flag_test]
    unfold a
    rw [lie_smul,← lie_skew,
      (mem_cocharWeight_adjoint f hf (-i.1) v).mp m,Int.cast_neg,neg_smul (i.1 : ℂ),neg_neg,smul_smul]
  refine ⟨⟨G.re a,G.re_clear a⟩,fun i v p => ?_⟩
  by_cases n : v = 0
  · simp [n]
  have wt : i.2 = -i.1 := by have := s.test p n; omega
  have q : G.lieCc v ∈ h.adj.piece i.swap := by
    simpa only [QSub.skin_bot,sup_bot_eq] using s.varnish.swap i v p
  have c := congrArg G.lieCc (act _ _ q)
  rw [lieCc_br,G.lieCc_invol,map_smulₛₗ G.lieCc _ (G.lieCc v),G.lieCc_invol] at c
  simp [wt] at c
  change ⁅v,G.re a⁆ = _
  rw [RealApproximation.re_eq,lie_smul,lie_add,act _ _ p,c]
  module

lemma weight_id (s : h.PureWeights) :
    ∃ x : RealLie G, (∀ v : G.lie, ⁅v,x.val⁆ - Complex.I • v ∈ h.day) ∧
      (∀ v : G.lie, G.ad (h iDel) v = v + (2 : ℂ) • ⁅⁅v,x.val⁆,x.val⁆) ∧
      (∀ v : G.lie, G.ad (h iDel) ⁅v,x.val⁆ = -⁅v,x.val⁆) := by
  obtain ⟨x,hx⟩ := generator s
  have e (v : G.lie) : ⁅v,x.val⁆ - Complex.I • v ∈ h.day ∧
      G.ad (h iDel) v = v + (2 : ℂ) • ⁅⁅v,x.val⁆,x.val⁆ ∧
      G.ad (h iDel) ⁅v,x.val⁆ = -⁅v,x.val⁆ := by
    refine h.adj.internal.induction v ?_ (by simp) ?_
    · rintro ⟨p,q⟩ w hw
      by_cases n : w = 0
      · simp [n]
      obtain ⟨a,b,c⟩ := s.test hw n
      change -1 ≤ p at a
      change p ≤ 1 at b
      change p + q = 0 at c
      rw [hx _ _ hw,smul_lie,hx _ _ hw,map_smul,h.adj_mem_piece.mp hw]
      refine ⟨?_,?_⟩
      · by_cases hp : 0 ≤ p
        · have m : w ∈ h.day := le_part h.adj.piece (p := fun i => 0 ≤ i.1) (p,q) hp hw
          exact h.day.sub_mem (h.day.smul_mem _ m) (h.day.smul_mem _ m)
        · have : p = -1 := by omega
          simp [this]
      · obtain rfl : q = -p := by omega
        interval_cases p <;> norm_num [char,iDel,smul_smul,Complex.I_mul_I,Complex.inv_I] <;> module
    · rintro u w ⟨a,b,c⟩ ⟨d,e,f⟩
      rw [add_lie,smul_add,add_sub_add_comm,map_add,add_lie,smul_add,map_add,b,c,e,f,neg_add]
      exact ⟨add_mem a d,by abel,rfl⟩
  exact ⟨x,fun v => (e v).1,fun v => (e v).2.1,fun v => (e v).2.2⟩

end JSP1045.PinkGrowth
#print axioms JSP1045.PinkGrowth.weight_id
