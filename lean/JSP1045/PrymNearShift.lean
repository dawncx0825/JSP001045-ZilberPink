import JSP1045.PrymNearRibbon

/-! In a relative node chart the local motion simply changes
the parameters and fixes both branch coordinates. -/
noncomputable section
namespace JSP1045.Prym.Near.Ribbon
open Set Filter Topology Metric Function
open OAI.NumberTheory.Transcendence Betti MumfordTate.M
open scoped unitInterval

variable {X S B : Type} [TopologicalSpace X] [TopologicalSpace S] [TopologicalSpace B]
    {a : S → B} {t : S → ℂ} {p : X → S} {d : X → X} {x : X}
    {J : Ribbon a t} {A : Set (X × ℂ)} {z : J.slab p A}

lemma axis_eq (y : J.slab p A) : (a ∘ p) (J.base p A y) = J.q (J.b p A y) := by
  rw [Function.comp_apply,J.section_eq p A]
  exact J.axis _

lemma time_eq (y : J.slab p A) (h : ‖J.r p A y‖ < J.δ) :
    (t ∘ p) (J.base p A y) = J.r p A y := by
  rw [Function.comp_apply,J.section_eq p A]
  exact J.right _ h

lemma slides_chart (cp : Continuous p)
    (c : RelativeChart (a ∘ p) (t ∘ p) d x)
    (m : J.base p A z ∈ c.e.source) (zero : J.r p A z = 0)
    (V : Set (ℂ × ℂ))
    (hv : ∀ᶠ y in 𝓝 (J.base p A z,(0 : ℂ)), y ∈ A ↔ (c.e y.1).2 ∈ V) :
    Slides (J.r p A) (J.b p A) z := by
  let k (w : J.slab p A × I) := (J.q w.2,(c.e (J.base p A w.1)).2)
  let g := c.e.symm ∘ k
  let w₀ := (z,J.b p A z)
  have f (y : J.slab p A) (hy : J.base p A y ∈ c.e.source) :
      k (y,J.b p A y) = c.e (J.base p A y) :=
    Prod.ext ((axis_eq y).symm.trans (c.axis _ hy).symm) rfl
  have f₀ : k w₀ ∈ c.e.target := by rw [show k w₀ = _ from f z m];exact c.e.map_source m
  have g₀ : g w₀ = J.base p A z := by unfold g; rw [Function.comp_apply,show k w₀ = _ from f z m,c.e.left_inv m]
  have cb : Continuous (fun w : J.slab p A × I => J.base p A w.1) :=
    (J.base p A).continuous.comp continuous_fst
  have cr : Continuous (fun w : J.slab p A × I => J.r p A w.1) :=
    (J.r p A).continuous.comp continuous_fst
  have o := (cb.tendsto w₀).eventually (c.e.open_source.eventually_mem m)
  have ck (w : J.slab p A × I) (hw : J.base p A w.1 ∈ c.e.source) : ContinuousAt k w :=
    (J.q.continuous.comp continuous_snd).continuousAt.prodMk
      ((c.e.continuousAt hw).snd.comp (f := fun u : J.slab p A × I => J.base p A u.1) (x := w) cb.continuousAt)
  have a₀ : Tendsto g (𝓝 w₀) (𝓝 (J.base p A z)) := by
    have h : ContinuousAt g w₀ := (c.e.symm.continuousAt f₀).comp (ck w₀ m)
    have u := h.tendsto
    rwa [g₀] at u
  have b₀ : Tendsto (p ∘ g) (𝓝 w₀) (𝓝 (J.j (J.b p A z,0))) := by
    have u := (cp.tendsto _).comp a₀
    rwa [J.section_eq p A z,zero] at u
  have r₀ : Tendsto (fun w : J.slab p A × I => J.r p A w.1) (𝓝 w₀) (𝓝 0) := by
    have u := cr.tendsto w₀
    change Tendsto _ _ (𝓝 (J.r p A z)) at u
    rwa [zero] at u
  apply slides_of_lift g
  filter_upwards [o,(ck w₀ m).eventually (c.e.open_target.eventually_mem f₀),
    (a₀.prodMk_nhds r₀).eventually hv,((cb.tendsto w₀).prodMk_nhds r₀).eventually hv,
    b₀.eventually (J.left _),r₀ (ball_mem_nhds _ J.pos)] with w ow tw ug ub le rad
  have mg : g w ∈ c.e.source := c.e.map_target tw
  have eg : c.e (g w) = k w := c.e.right_inv tw
  have Et : t (p (g w)) = J.r p A w.1 := by
    change (t ∘ p) (g w) = _
    rw [c.value _ mg,eg]
    exact (c.value _ ow).symm.trans (time_eq w.1 (mem_ball_zero_iff.mp rad))
  have Ea : a (p (g w)) = J.q w.2 := (c.axis _ mg).symm.trans (congrArg Prod.fst eg)
  refine ⟨(c.e.symm.continuousAt tw).comp (ck w ow),?_,ug.mpr ?_,?_⟩
  · have e : J.j (w.2,t (p (g w))) = p (g w) := le _ Ea
    rwa [Et,eq_comm] at e
  · change (c.e (g w)).2 ∈ V
    rw [eg]
    exact ub.mp w.1.prop.2
  · intro e
    change c.e.symm (k w) = _
    have e' : k w = c.e (J.base p A w.1) := by
      have b : w = (w.1,J.b p A w.1) := Prod.ext rfl e
      exact (congrArg k b).trans (f _ ow)
    rw [e',c.e.left_inv ow]

end JSP1045.Prym.Near.Ribbon
#print axioms JSP1045.Prym.Near.Ribbon.slides_chart
