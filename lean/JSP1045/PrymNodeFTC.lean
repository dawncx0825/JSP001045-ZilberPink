import Mathlib.Tactic.Abel
import OAI.NumberTheory.Transcendence.Geo.Betti.Path
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Integrating on an interval from local primitive germs. The pullback
of a closed one-cochain to the interval has a global primitive even when
the image contains an entire vanishing cycle. -/
noncomputable section
set_option maxHeartbeats 320000
namespace JSP1045.Prym.Graph
open OAI.NumberTheory.Transcendence Betti
open Set Filter Topology MeasureTheory
open scoped unitInterval Interval
variable {X : Type} [TopologicalSpace X] {c : (cochain ℂ X).E 1} {a b : ℝ}

lemma segment_mem (a b : ℝ) (i : I) : Path.segment a b i ∈ uIcc a b := by
  rw [← segment_eq_uIcc,← Path.range_segment]
  exact mem_range_self _

private lemma interval_primitive (hc : (cochain ℂ X).Cycle c)
    (g : ℝ → X) (cg : ContinuousOn g (uIcc a b)) :
    ∃ F : ℝ → ℂ, ∀ x ∈ uIcc a b, ∀ y ∈ uIcc a b,
      ∀ p : Path (g x) (g y), (∀ i, g (Path.segment x y i) = p i) →
      pathEval p c = F y - F x := by
  have : ContractibleSpace (uIcc a b) :=
    (convex_uIcc a b).contractibleSpace ⟨a,left_mem_uIcc⟩
  let G : C(uIcc a b,X) := ⟨_,continuousOn_iff_continuous_domRestrict.mp cg⟩
  obtain ⟨w,hw⟩ := (Cx.exact_iff.mp (cohom_subsingleton_contractible (by decide)) _
    (hc.map (pull ℂ G))).exists_d_eq (i := 0) (by decide)
  refine ⟨fun t => evalZero w (Set.projIcc _ _ min_le_max t),?_⟩
  intro x hx y hy p hp
  have inS (i : I) : Path.segment x y i ∈ uIcc a b :=
    uIcc_subset_uIcc hx hy (segment_mem x y i)
  let q : Path (⟨x,hx⟩ : uIcc a b) ⟨y,hy⟩ :=
    ⟨⟨fun i => ⟨_,inS i⟩,(Path.segment x y).continuous.subtype_mk _⟩,
      Subtype.ext (Path.segment x y).source,Subtype.ext (Path.segment x y).target⟩
  have h := pathEval_d q w
  rw [hw,pathEval_pull,pathEval_congr (p := q.map G.continuous) (q := p) hp] at h
  have e (u) (hu : u ∈ uIcc a b) : (⟨u,hu⟩ : uIcc a b) =
      Set.projIcc (min a b) (max a b) min_le_max u :=
    (Set.projIcc_of_mem _ hu).symm
  exact h.trans (congrArg₂ (fun l r => evalZero w l - evalZero w r) (e y hy) (e x hx))

def LocalChange (c : (cochain ℂ X).E 1) (g : ℝ → X) (d : ℝ → ℂ) (x : ℝ) :=
  ∃ U ∈ 𝓝 (g x), ∃ f : X → ℂ,
    (∀ {y z} (p : Path y z), (∀ i, p i ∈ U) → pathEval p c = f z - f y) ∧
    HasDerivAt (f ∘ g) (d x) x

theorem integrate_path (hc : (cochain ℂ X).Cycle c)
    (g : ℝ → X) (cg : ContinuousOn g (uIcc a b)) (d : ℝ → ℂ)
    (hd : ∀ x ∈ uIcc a b, LocalChange c g d x)
    (hI : IntervalIntegrable d volume a b) {x y : X} (p : Path x y)
    (hp : ∀ i, g (Path.segment a b i) = p i) :
    pathEval p c = ∫ t in a..b, d t := by
  obtain ⟨F,hF⟩ := interval_primitive hc g cg
  have hx : g a = x := by simpa using hp 0
  have hy : g b = y := by simpa using hp 1
  subst x y
  have der (u) (hu : u ∈ uIcc a b) : HasDerivWithinAt F (d u) (uIcc a b) u := by
    obtain ⟨U,hU,f,inc,df⟩ := hd u hu
    obtain ⟨r,hr,small⟩ := Metric.mem_nhdsWithin_iff.mp ((cg u hu).preimage_mem_nhdsWithin hU)
    have agree : ∀ᶠ v in 𝓝[uIcc a b] u, F v = (f ∘ g) v + (F u - f (g u)) := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds u hr)]
        with v hv near
      have sub (i : I) : Path.segment u v i ∈ uIcc a b :=
        uIcc_subset_uIcc hu hv (segment_mem u v i)
      let l := Path.segment u v
      have e : Continuous (g ∘ l) := cg.comp_continuous l.continuous sub
      let q : Path (g u) (g v) := ⟨⟨_,e⟩,congrArg g l.source,congrArg g l.target⟩
      have val := inc q (fun i => small ⟨(convex_ball u r).segment_subset
        (Metric.mem_ball_self hr) near (by rw [← Path.range_segment];exact mem_range_self i),sub i⟩)
      rw [hF u hu v hv q (fun _ => rfl)] at val
      change F v = f (g v) + _
      rw [← sub_add_cancel (F v) (F u),val]
      abel
    exact ((df.add_const (F u - f (g u))).hasDerivWithinAt).congr_of_eventuallyEq
      agree (by simp)
  rw [hF a left_mem_uIcc b right_mem_uIcc p hp]
  symm
  apply intervalIntegral.integral_eq_sub_of_hasDeriv_right _ _ hI
  · exact fun u hu => (der u hu).continuousWithinAt
  · intro u hu
    exact ((der u (Ioo_subset_Icc_self hu)).hasDerivAt (Icc_mem_nhds hu.1 hu.2)).hasDerivWithinAt

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.integrate_path
