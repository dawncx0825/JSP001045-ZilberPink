import JSP1045.FiniteLeaf
import JSP1045.FixedComparison
import JSP1045.RelativeChart

/-! Relative charts only require a rational surjection at each point on
the distinguished fiber. A common surjection is chosen after restriction
to the level retraction in an analytic coordinate ball. -/
noncomputable section
namespace JSP1045
open AlgebraicGeometry Set Module Matrix Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.Groups OAI.NumberTheory.Transcendence.GeometricPeriods
open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.AG
open OAI.AlgebraicGeometry.ZilberPink.Period
open OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates.Direct
open OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open OAI.NumberTheory.Transcendence.GeometricPeriods.Swell

section
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
variable {G : AGp (Sp ℂ)} (d : G.SemiData)
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
variable {ι κ : Type} [Fintype ι] [Fintype κ]
variable {a : ι → ℂ} {f : (ι → ℂ) → κ → ℂ} {b : (κ → ℂ) → B}
variable {V W₀ : Set (κ → ℂ)} [Fact (ZLC V)] {j : (κ → ℂ) → Points d}
variable {W Y : Set (Points d)} {n : Type} [Fintype n] [DecidableEq n]
variable {M : (ι → ℂ) → MHS n} {N : Subgroup (GL n ℂ)}
variable {u : (ι → ℂ) → LieG G}

theorem quotient_vertical_leaf_of_pointwise (hj : FiniteChart V j)
    (cw : ZC W₀) (iw : ZI W₀) (wv : W₀ ⊆ V) (dw : zcl (j '' W₀) = W)
    (hf : AnalyticAt ℂ f a) (hb : AnalyticAt ℂ (b ∘ f) a)
    (reg : Function.Surjective (fderiv ℂ (b ∘ f) a))
    (hx : f a ∈ W₀) (fixed : ∀ x ∈ W₀, b x = b (f a))
    (lift : ∀ L ∈ 𝓝 a, f '' L ∈ 𝓝[W₀] (f a))
    (hol : ∀ r : (ι → ℂ) → ι → ℂ, AnalyticAt ℂ r a → r a = a →
      (∀ᶠ y in 𝓝 a, b (f (r y)) = b (f a)) → AnalyticAt ℂ (u ∘ r) a)
    (fil : FilteredAt M a)
    (fiber : ∀ᶠ s in 𝓝 a, b (f s) = b (f a) → f s ∈ V ∧ j (f s) ∈ Y ∧
      expG d (u s) = j (f s) ∧ (M s).mt ≤ N ∧
      ∃ A : Matrix (Option (BettiFrame.Index G)) n ℂ, Function.Surjective A.mulVecLin ∧
        (M s).IsHom ((BettiFrame.data d).homology.markedMHS (u s)) A)
    (hw : expG d (u a) ∈ W)
    (cy : ZC Y) (maxi : Maximal (Atypical (torsionCoset d) Y) W)
    (gain : dimZ W₀ + finrank ℂ B +
      orbitRank (tangent N) (M a).F ≤
      finrank ℂ (fderiv ℂ f a).range + mtRank (M a)) :
    (∀ᶠ s in 𝓝 a, b (f s) = b (f a) → f s ∈ W₀) ∧
    orbitRank (tangent N) (M a).F ≤
      mtRank (M a) := by
  obtain ⟨r,hr,er,level,keep,tan⟩ := DegreeEstimates.level_retract hb (full_rank_near hb reg)
  have rank := vertical_rank hf hr er tan
  have hu := hol r hr er level
  have tr : Tendsto r (𝓝 a) (𝓝 a) := by simpa only [er] using hr.continuousAt.tendsto
  have filt : FilteredAt (M ∘ r) a := by
    obtain ⟨hw,g,hg,hf⟩ := fil
    refine ⟨?_,g ∘ r,fun i j => ?_,?_⟩
    · simpa only [Function.comp_apply,er] using tr.eventually hw
    · exact (show AnalyticAt ℂ (fun y => (g y).val i j) (r a) by rw [er]; exact hg i j).comp hr
    · simpa only [Function.comp_apply,er] using tr.eventually hf
  obtain ⟨A,surj,comp⟩ := fixed_projection (BettiFrame.data d).homology filt hu
    ((level.and (tr.eventually fiber)).mono fun s hs => (hs.2 hs.1).2.2.2.2)
  have ha : (M a).IsHom ((BettiFrame.data d).homology.markedMHS (u a)) A := by
    simpa only [Function.comp_apply,er] using comp.self_of_nhds
  have af : AnalyticAt ℂ (f ∘ r) a :=
    (show AnalyticAt ℂ f (r a) by rw [er]; exact hf).comp hr
  obtain ⟨ε,hε,sub⟩ := Metric.mem_nhds_iff.mp
    ((hu.eventually_analyticAt.and af.eventually_analyticAt).and (level.and ((tr.eventually fiber).and comp)))
  let U := Metric.ball a ε
  have mem : a ∈ U := Metric.mem_ball_self hε
  have basic (s) (hs : s ∈ U) := (sub hs).2.2.1 (sub hs).2.1
  have cover : W₀ ⊆ zcl ((f ∘ r) '' U) := by
    apply ReturnEstimates.subset_zcl_of_germ iw cw.zk hx
    apply mem_of_superset (inter_mem (lift _ (inter_mem (Metric.isOpen_ball.mem_nhds mem) keep))
        self_mem_nhdsWithin)
    rintro _ ⟨⟨s,⟨hs,k⟩,rfl⟩,hz⟩
    exact ⟨s,hs,congrArg f (k (fixed _ hz))⟩
  obtain ⟨eq,le⟩ := finite_chart_leaf d (f := f ∘ r) (u := u ∘ r) (M := M ∘ r) hj iw.nonempty cw wv dw
    Metric.isOpen_ball ((convex_ball ..).isConnected ⟨_,mem⟩) mem (fun _ hs => (sub hs).1.1)
    (fun s hs => (basic s hs).1) (fun s hs => (basic s hs).2.1)
    (fun s hs => (basic s hs).2.2.1) cover hw surj ha (fun s hs => (sub hs).2.2.2)
    (by simpa only [er] using (basic a mem).2.2.2.1) (fun s hs => (basic s hs).2.2.2.1) cy maxi
    (fun _ hs => (sub hs).1.2)
    (by omega)
  refine ⟨?_,le⟩
  filter_upwards [Metric.isOpen_ball.eventually_mem mem,keep] with s hs h e
  exact eq.subset (subset_zcl ⟨s,hs,congrArg f (h e)⟩)

end

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]

structure PointwiseChart (q : Question) (b : q.Space →L[ℂ] B) (z : q.Space) where
  split : SplitAt b q.Z z
  G : AGp (Sp ℂ)
  d : G.SemiData
  V : Set q.Space
  lc : Fact (ZLC V)
  j : q.Space → Points d
  emb : letI := lc; FiniteChart V j
  Y : Set (Points d)
  W : Set (Points d)
  W₀ : Set q.Space
  point : z ∈ W₀
  sub : W₀ ⊆ q.Z
  fixed : ∀ y ∈ W₀, b y = b z
  inside : W₀ ⊆ V
  closed : ZC W₀
  irr : ZI W₀
  dim : dimZ W₀ + finrank ℂ B ≤ dimZ q.Z
  hull : zcl (j '' W₀) = W
  cy : ZC Y
  maxi : Maximal (Atypical (torsionCoset d) Y) W
  around : ∀ᶠ y in 𝓝 z, y ∈ q.Y → b y = b z → y ∈ V ∧ j y ∈ Y
  compat : ∀ y ∈ V ∩ q.sector, ∀ v, expG d v = j y → ∃ A : Matrix (Option (BettiFrame.Index G)) q.X.n ℂ,
    Function.Surjective A.mulVecLin ∧ (q.X.V.fiber (q.mark y)).IsHom
      ((BettiFrame.data d).homology.markedMHS v) A

variable {q : Question} {b : q.Space →L[ℂ] B} {z : q.Space}
variable {ι : Type} [Fintype ι] {U : Set (ι → ℂ)} {a : ι → ℂ} {f : (ι → ℂ) → q.Space}
variable {N : Subgroup (GL q.X.n ℂ)}

attribute [local instance] expTheory

theorem PointwiseChart.test (C : PointwiseChart q b z) (good : q.X.Good)
    (ho : IsOpen U) (ha : a ∈ U) (hf : AnalyticAt ℂ f a)
    (fy : f '' U ⊆ q.Y) (sect : MapsTo f U q.sector) (ez : f a = z)
    (lift : ∀ S ∈ 𝓝 a, f '' S ∈ 𝓝[q.Z] z)
    (reg : Function.Surjective (fderiv ℂ (b ∘ f) a))
    (hm : ∀ t ∈ U, (q.X.V.fiber (q.mark (f t))).mt ≤ N)
    (gain : dimZ q.Z + orbitRank (tangent N) (q.X.V.fiber (q.mark z)).F ≤
      finrank ℂ (fderiv ℂ f a).range + mtRank (q.X.V.fiber (q.mark z))) :
    (∀ᶠ t in 𝓝 a, b (f t) = b z → f t ∈ q.Z) ∧
    orbitRank (tangent N) (q.X.V.fiber (q.mark z)).F ≤ mtRank (q.X.V.fiber (q.mark z)) := by
  subst z
  let _ := C.lc
  have near : ∀ᶠ t in 𝓝 a, b (f t) = b (f a) → f t ∈ C.V ∧ C.j (f t) ∈ C.Y := by
    filter_upwards [ho.eventually_mem ha,hf.continuousAt.eventually C.around] with t ht h
    exact h (fy (mem_image_of_mem f ht))
  have surj : Function.Surjective (expG C.d) := (JSP1045.good C.d).exp_surjective (Sp.pt (.id ℂ))
  obtain ⟨v,hv⟩ := surj (C.j (f a))
  obtain ⟨l,hl,_,inv⟩ := (exp_iso C.d v).exists_inverse
  rw [hv] at hl inv
  have hw : expG C.d (l (C.j (f a))) ∈ C.W := by
    rw [show expG C.d (l (C.j (f a))) = C.j (f a) from inv.self_of_nhds,← C.hull]
    exact subset_zcl (mem_image_of_mem _ C.point)
  have localInv : ∀ᶠ t in 𝓝 a, f t ∈ C.V → expG C.d (l (C.j (f t))) = C.j (f t) := by
    have h := (C.emb.morph.continuous.continuousAt (x := (⟨f a,C.inside C.point⟩ : C.V))).eventually inv
    rw [nhds_subtype_eq_comap] at h
    obtain ⟨D,hd,sub⟩ := Filter.mem_comap.mp h
    filter_upwards [hf.continuousAt.preimage_mem_nhds hd] with t ht mem
    exact sub (show (⟨f t,mem⟩ : C.V) ∈ Subtype.val ⁻¹' D from ht)
  have fil : FilteredAt (fun t => q.X.V.fiber (q.mark (f t))) a := by
    classical
    let z (t) := if t ∈ U then f t ∘ q.π else f a ∘ q.π
    have eq : (fun t => f t ∘ q.π) =ᶠ[𝓝 a] z := by
      filter_upwards [ho.eventually_mem ha] with t ht
      simp [z,ht]
    have hz : AnalyticAt ℂ z a :=
      (AnalyticAt.pi fun i => analyticAt_pi_iff.mp hf (q.π i)).congr eq
    have hs (t) : z t ∈ q.X.U q.j := by
      unfold z
      split_ifs with ht
      · exact sect ht
      · exact sect ha
    obtain ⟨hw,g,hg,hf⟩ := filtered hz good hs
    refine ⟨?_,g,hg,?_⟩
    · filter_upwards [hw,eq] with t ht et
      simp only [Function.comp_apply,← et,← eq.self_of_nhds] at ht; exact ht
    · filter_upwards [hf,eq] with t ht et
      simp only [Function.comp_apply,← et,← eq.self_of_nhds] at ht; exact ht
  have h := quotient_vertical_leaf_of_pointwise C.d (u := fun t => l (C.j (f t)))
    (M := fun t => q.X.V.fiber (q.mark (f t))) C.emb C.closed C.irr C.inside C.hull
    hf ((b.analyticAt _).comp hf) reg C.point C.fixed
    (fun S hS => nhdsWithin_mono _ C.sub (lift S hS)) (by
      intro r hr er lev
      have ht : Tendsto r (𝓝 a) (𝓝 a) := by simpa only [er] using hr.continuousAt.tendsto
      have fv : ∀ᶠ y in 𝓝 a, f (r y) ∈ C.V :=
        ((ht.eventually near).and lev).mono fun _ h => (h.1 h.2).1
      have h := BettiFrame.hol_chart C.d C.emb.morph
        ((show AnalyticAt ℂ f (r a) by rw [er]; exact hf).comp hr) fv
      have hl' : HolAt l ((C.j ∘ (f ∘ r)) a) := by
        simp only [Function.comp_apply,er]
        exact hl
      exact holAt_iff.mp (hl'.comp h)) fil (by
      filter_upwards [near,ho.eventually_mem ha,localInv] with t h ht he e
      have mem : f t ∈ C.V ∩ q.sector := ⟨(h e).1,sect ht⟩
      exact ⟨(h e).1,(h e).2,he mem.1,hm t ht,C.compat _ mem _ (he mem.1)⟩)
    hw C.cy C.maxi
    ((Nat.add_le_add_right C.dim _).trans gain)
  exact ⟨h.1.mono fun _ e he => C.sub (e he),h.2⟩

end JSP1045
#print axioms JSP1045.PointwiseChart.test
