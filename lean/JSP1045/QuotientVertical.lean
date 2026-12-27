import JSP1045.VerticalRank
import JSP1045.QuotientLeaf
import JSP1045.StemProjection
import OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates.Retract

/-! Slice an analytic motion at a regular value of the parameter map.
All semiabelian inputs refer to just the single fibre through the centre. -/
noncomputable section
namespace JSP1045
open AlgebraicGeometry Set Module Matrix Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.Groups
open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.AG
open OAI.AlgebraicGeometry.ZilberPink.Period

variable {G : AGp (Sp ℂ)} (d : G.SemiData)
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
variable {ι κ : Type} [Fintype ι] [Fintype κ]
variable {a : ι → ℂ} {f : (ι → ℂ) → κ → ℂ} {b : (κ → ℂ) → B}
variable {V W₀ : Set (κ → ℂ)} [Fact (ZLC V)] {j : (κ → ℂ) → Points d}
variable {W Y : Set (Points d)} {n : Type} [Fintype n] [DecidableEq n]
variable {M : (ι → ℂ) → MHS n} {X : MHS n} {N : Subgroup (GL n ℂ)}
variable {A : Matrix (Option (BettiFrame.Index G)) n ℂ}
variable {u : (ι → ℂ) → LieG G} {w : LieG G}

theorem quotient_vertical_leaf (hj : Imm (V.domRestrict j)) (sm : Smooth (model V).π)
    (cw : ZC W₀) (iw : ZI W₀) (wv : W₀ ⊆ V) (dw : zcl (j '' W₀) = W)
    (hf : AnalyticAt ℂ f a) (hb : AnalyticAt ℂ (b ∘ f) a)
    (reg : Function.Surjective (fderiv ℂ (b ∘ f) a))
    (hx : f a ∈ W₀) (fixed : ∀ x ∈ W₀, b x = b (f a))
    (lift : ∀ L ∈ 𝓝 a, f '' L ∈ 𝓝[W₀] (f a))
    (hol : ∀ r : (ι → ℂ) → ι → ℂ, AnalyticAt ℂ r a → r a = a →
      (∀ᶠ y in 𝓝 a, b (f (r y)) = b (f a)) → AnalyticAt ℂ (u ∘ r) a)
    (fiber : ∀ᶠ s in 𝓝 a, b (f s) = b (f a) → f s ∈ V ∧ j (f s) ∈ Y ∧
      expG d (u s) = j (f s) ∧ (M s).mt ≤ N ∧
      (M s).IsHom ((BettiFrame.data d).homology.markedMHS (u s)) A)
    (hw : expG d w ∈ W) (hn : X.mt ≤ N)
    (surj : Function.Surjective A.mulVecLin)
    (comp : X.IsHom ((BettiFrame.data d).homology.markedMHS w) A)
    (cy : ZC Y) (maxi : Maximal (Atypical (torsionCoset d) Y) W)
    (gain : dimZ W₀ + finrank ℂ B +
      orbitRank (tangent N) X.F ≤
      finrank ℂ (fderiv ℂ f a).range + mtRank X) :
    (∀ᶠ s in 𝓝 a, b (f s) = b (f a) → f s ∈ W₀) ∧
    orbitRank (tangent N) X.F ≤
      mtRank X := by
  obtain ⟨r,hr,er,level,keep,tan⟩ := DegreeEstimates.level_retract hb (full_rank_near hb reg)
  have rank := vertical_rank hf hr er tan
  have hu := hol r hr er level
  have tr : Tendsto r (𝓝 a) (𝓝 a) := by simpa only [er] using hr.continuousAt.tendsto
  obtain ⟨ε,hε,sub⟩ := Metric.mem_nhds_iff.mp
    (hu.eventually_analyticAt.and (level.and (tr.eventually fiber)))
  let U := Metric.ball a ε
  have mem : a ∈ U := Metric.mem_ball_self hε
  have basic (s) (hs : s ∈ U) := (sub hs).2.2 (sub hs).2.1
  have cover : W₀ ⊆ zcl ((f ∘ r) '' U) := by
    apply ReturnEstimates.subset_zcl_of_germ iw cw.zk hx
    apply mem_of_superset (inter_mem (lift _ (inter_mem (Metric.isOpen_ball.mem_nhds mem) keep))
        self_mem_nhdsWithin)
    rintro _ ⟨⟨s,⟨hs,k⟩,rfl⟩,hz⟩
    exact ⟨s,hs,congrArg f (k (fixed _ hz))⟩
  obtain ⟨eq,le⟩ := quotient_chart_of_rank d (f := f ∘ r) (u := u ∘ r) (M := M ∘ r) hj cw wv dw
    Metric.isOpen_ball ((convex_ball ..).isConnected ⟨_,mem⟩) mem (fun _ hs => (sub hs).1)
    (fun s hs => (basic s hs).1) (fun s hs => (basic s hs).2.1)
    (fun s hs => (basic s hs).2.2.1) cover hw surj comp (fun s hs => (basic s hs).2.2.2.2)
    hn (fun s hs => (basic s hs).2.2.2.1) cy maxi
    (chart_log_rank d (f := f ∘ r) hj sm hu
      ((Metric.isOpen_ball.eventually_mem mem).mono fun s hs => (basic s hs).1)
      ((Metric.isOpen_ball.eventually_mem mem).mono fun s hs => (basic s hs).2.2.1))
    (by omega)
  refine ⟨?_,le⟩
  filter_upwards [Metric.isOpen_ball.eventually_mem mem,keep] with s hs h e
  exact eq.subset (subset_zcl ⟨s,hs,congrArg f (h e)⟩)

end JSP1045
