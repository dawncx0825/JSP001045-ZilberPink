import JSP1045.PrymNearRibbon

/-! One time section over each path in a fixed neighborhood of a
point on the zero divisor. The times outside the working disk are
clamped without moving the free parameters. -/
noncomputable section
namespace JSP1045.Prym.Near
open Set Filter Topology Metric Function
open OAI.NumberTheory.Transcendence Analytic
open scoped unitInterval

variable {S B : Type} [TopologicalSpace S] [TopologicalSpace B]
    {a : S → B} {t : S → ℂ} {y : S}

def Coherent (J : Ribbon a t) (U : Set S) (δ : ℝ) (γ : C(I,S)) : Prop :=
  J.δ = δ ∧ (∀ i, J.j (i,0) = γ i) ∧
    ∀ i z, z ∈ U → a z = J.q i → ‖t z‖ < δ → J.j (i,t z) = z

lemma Coherent.axis {J : Ribbon a t} {U : Set S} {δ : ℝ} {γ : C(I,S)}
    (h : Coherent J U δ γ) (i) : J.q i = a (γ i) := by
  rw [← h.2.1]
  exact (J.axis (i,0)).symm

theorem strip [Plots S] [Plots B] (iso : HolIsoAt (fun z => (a z,t z)) y) (z : t y = 0) :
    ∃ U ∈ 𝓝 y, ∃ V ∈ 𝓝 y, ∃ δ : ℝ, 0 < δ ∧ ∀ γ : C(I,S),
      (∀ i, γ i ∈ V) → (∀ i, t (γ i) = 0) → ∃ J : Ribbon a t, Coherent J U δ γ := by
  obtain ⟨e,m,eq⟩ := iso.exists_chart
  have e₁ (u) : (e u).1 = a u := congrArg Prod.fst (congrFun eq u)
  have e₂ (u) : (e u).2 = t u := congrArg Prod.snd (congrFun eq u)
  have o : e.target ∈ 𝓝 (a y,0) := by rw [← z,← show e y = (a y,t y) from congrFun eq _]; exact e.open_target.mem_nhds (e.map_source m)
  obtain ⟨K,hk,L,hl,sub⟩ := mem_nhds_prod_iff.mp o
  obtain ⟨r,pos,room⟩ := Metric.mem_nhds_iff.mp hl
  let δ := r/2
  have p : 0 < δ := half_pos pos
  have q (u : ℂ) : 0 < max δ ‖u‖ := p.trans_le (le_max_left ..)
  let f : C(ℂ,ℂ) := ⟨fun u => (δ / max δ ‖u‖) • u,
    (continuous_const.div (continuous_const.max continuous_norm)
      (fun u => (q u).ne')).smul continuous_id⟩
  have im (u) : f u ∈ L := by
    apply room
    rw [mem_ball_zero_iff]
    change ‖(δ / max δ ‖u‖) • u‖ < r
    rw [norm_smul,Real.norm_of_nonneg (div_pos p (q u)).le]
    exact lt_of_le_of_lt ((mul_le_mul_of_nonneg_left (le_max_right δ ‖u‖)
      (div_pos p (q u)).le).trans_eq (div_mul_cancel₀ δ (q u).ne')) (half_lt_self pos)
  have fix (u) (hu : ‖u‖ < δ) : f u = u := by
    change (δ / max δ ‖u‖) • u = u
    rw [max_eq_left hu.le,div_self p.ne',one_smul]
  have mo := e.open_source.mem_nhds m
  refine ⟨e.source,mo,e.source ∩ a ⁻¹' K,inter_mem mo (iso.holAt.fst.continuousAt hk),δ,p,?_⟩
  intro γ hv ht
  have ca : Continuous (a ∘ γ) := by
    have c := e.toOpenPartialHomeomorph.continuousOn.comp_continuous γ.continuous (fun i => (hv i).1)
    exact c.fst.congr (fun i => e₁ _)
  let j : C(I × ℂ,S) := ⟨fun w => e.symm (a (γ w.1),f w.2),
    e.toOpenPartialHomeomorph.symm.continuousOn.comp_continuous
      ((ca.comp continuous_fst).prodMk (f.continuous.comp continuous_snd))
      (fun w => sub ⟨(hv w.1).2,im _⟩)⟩
  have inv (w) : e (j w) = (a (γ w.1),f w.2) := e.right_inv (sub ⟨(hv w.1).2,im _⟩)
  have left (i) (x : S) (hx : x ∈ e.source) (eqx : a x = a (γ i)) (nx : ‖t x‖ < δ) :
      j (i,t x) = x := by
    change e.symm (a (γ i),f (t x)) = x
    rw [fix _ nx,← eqx,← show e x = _ from congrFun eq x,e.left_inv hx]
  have ctr (i) : j (i,0) = γ i := by
    have v := left i _ (hv i).1 rfl (by rw [ht,norm_zero];exact p)
    rwa [ht] at v
  refine ⟨⟨j,⟨_,ca⟩,δ,p,fun w => (e₁ _).symm.trans (congrArg Prod.fst (inv w)),
    fun w h => (e₂ _).symm.trans ((congrArg Prod.snd (inv w)).trans (fix _ h)),?_⟩,rfl,ctr,left⟩
  intro i
  rw [ctr]
  have mi := (hv i).1
  have at0 : Tendsto t (𝓝 (γ i)) (𝓝 0) := by
    have k := (e.toOpenPartialHomeomorph.continuousAt mi).snd.tendsto
    change Tendsto (fun x => (e x).2) (𝓝 (γ i)) (𝓝 (e (γ i)).2) at k
    rw [e₂,ht] at k
    exact k.congr e₂
  filter_upwards [e.open_source.eventually_mem mi,at0 (ball_mem_nhds _ p)] with u hu nu
  exact fun k ek => left k u hu ek (mem_ball_zero_iff.mp nu)

end JSP1045.Prym.Near
#print axioms JSP1045.Prym.Near.strip
