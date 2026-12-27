import JSP1045.GenericSection
import JSP1045.PointwiseRigidity
import JSP1045.SpreadFinite

/-! It suffices to compare the period system in each conjugate fibre.
The relative dimension inequality and local sections are automatic. -/
noncomputable section
namespace JSP1045
open AlgebraicGeometry Set Module Matrix Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.Groups OAI.NumberTheory.Transcendence.GeometricPeriods
open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.AG
open OAI.AlgebraicGeometry.ZilberPink.Period
open OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates.Direct
open OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates


section
attribute [local instance high] zar
variable {X : Type} [Var X] [QForm X] {U : Set X}
lemma conj_zi (σ : QGal) (i : ZI U) : ZI (qconj σ '' U) :=
  IsIrreducible.image i _ (zcontinuous_qconj σ).continuousOn
lemma conj_zc (σ : QGal) (c : ZC U) : ZC (qconj σ '' U) :=
  (qconjHomeo σ).isClosedMap _ c
end

variable {I : Type} [Fintype I] {q : Question}

structure ConjugateChart (q : Question) (b : q.Space →L[ℂ] (I → ℂ))
    (W₀ : Set q.Space) (z : q.Space) where
  G : AGp (Sp ℂ)
  d : G.SemiData
  V : Set q.Space
  lc : Fact (ZLC V)
  j : q.Space → Points d
  emb : letI := lc; FiniteChart V j
  Y : Set (Points d)
  W : Set (Points d)
  inside : W₀ ⊆ V
  hull : zcl (j '' W₀) = W
  cy : ZC Y
  maxi : Maximal (Atypical (torsionCoset d) Y) W
  around : ∀ᶠ y in 𝓝 z, y ∈ q.Y → b y = b z → y ∈ V ∧ j y ∈ Y
  compat : ∀ y ∈ V ∩ q.sector, ∀ v, expG d v = j y → ∃ A : Matrix (Option (BettiFrame.Index G)) q.X.n ℂ,
    Function.Surjective A.mulVecLin ∧ (q.X.V.fiber (q.mark y)).IsHom
      ((BettiFrame.data d).homology.markedMHS v) A

theorem conjugate_rigid {W : Set q.Space} (i : ZI W) (c : ZC W) (model : q.Z = spread W)
    (b : q.Space →L[ℂ] (I → ℂ)) (ι : I → q.a) (proj : ∀ y j, b y j = y (ι j))
    {t : I → ℂ} (gt : GenericPoint univ t) (wf : ∀ y ∈ W, b y = t)
    (good : q.X.Good) (chart : ∀ σ : QGal, ∀ y ∈ qconj σ '' W, y ∈ q.sector →
      Nonempty (ConjugateChart q b (qconj σ '' W) y)) : q.Rigid := by
  have hb : QMorph b := QMorph.congr (QMorph.pi fun j => QMorph.id.apply (ι j))
    (fun y => funext fun j => (proj y j).symm)
  obtain ⟨a,ha,hg⟩ := spread_generic i c.zk
  apply pointwise_rigidity (b := b) good
  intro x r h eq
  have sub : q.Zq r x ⊆ q.Z := fun _ hy => eq.subset (area_hull hy)
  have op : ∀ y ∈ q.Zq r x, q.Zq r x ∈ 𝓝[q.Z] y := by
    intro y hy
    rw [← eq,← area_hull_eq hy,r.nhdsWithin_hull (h.repoint hy).mem]
    exact h.germ_of_mem good hy
  filter_upwards [generic_area (eq ▸ r.zi_hull h.mem) (eq ▸ r.zc_hull h.mem) sub op]
    with y hy
  have gy : GenericPoint univ (b y.val) := by
    refine ⟨mem_univ _,fun T ct dt m => gt.2 T ct dt ?_⟩
    rw [← wf a ha]
    exact hy.2 _ (ct.preimage hb.morph) (dt.preimage hb) m (model.symm ▸ hg.1)
  have split : SplitAt b q.Z y.val := by
    rw [← eq,← area_hull_eq y.prop]
    exact stem_split (h.repoint y.prop).mem b ι proj gy
  obtain ⟨σ,e⟩ := hg.conj (show GenericPoint (spread W) y.val by rwa [← model])
  have p : y.val ∈ qconj σ '' W := ⟨a,ha,e⟩
  obtain ⟨C⟩ := chart σ y.val p (area_sector y.prop)
  have fixed : ∀ z ∈ qconj σ '' W, b z = b y.val := fun _ hz =>
    (mem_singleton_iff.mp (conj_fibre hb wf σ hz).2).trans
      (mem_singleton_iff.mp (conj_fibre hb wf σ p).2).symm
  have dim := spread_dimension hb gt i.nonempty wf σ
  rw [← model] at dim
  refine ⟨⟨split,C.G,C.d,C.V,C.lc,C.j,C.emb,C.Y,C.W,_,p,?_,fixed,C.inside,
    conj_zc σ c,conj_zi σ i,dim,C.hull,C.cy,C.maxi,C.around,C.compat⟩⟩
  rw [model]
  exact conj_subset_spread σ

end JSP1045
