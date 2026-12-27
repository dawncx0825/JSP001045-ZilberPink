import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.AnalyticCoordinates
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.UnitInterval

/-! Interpolate any converging sequence in the unit interval at a
prescribed sequence of strictly decreasing positive times. -/
noncomputable section
namespace JSP1045.Prym.Fan
open Filter Topology Set
open scoped unitInterval OnePoint

lemma interpolate_real {t : ℕ → I} {x : ℕ → ℝ} {a : ℝ} (h : StrictAnti t)
    (pos : ∀ n, 0 < t n) (lim : Tendsto t atTop (𝓝 0)) (s : Tendsto x atTop (𝓝 a)) :
    ∃ f : C(I,ℝ), f 0 = a ∧ ∀ n, f (t n) = x n := by
  let e : OnePoint ℕ → I := OnePoint.rec 0 t
  have c : Continuous e := (OnePoint.continuous_iff_from_nat _).mpr lim
  have inj : Function.Injective e := by
    intro i j
    induction i using OnePoint.rec <;> induction j using OnePoint.rec
    · exact fun _ => rfl
    · exact fun eq => False.elim ((pos _).ne eq)
    · exact fun eq => False.elim ((pos _).ne' eq)
    exact fun eq => congrArg _ (h.injective eq)
  let y : OnePoint ℕ → ℝ := OnePoint.rec a x
  have cy : Continuous y := (OnePoint.continuous_iff_from_nat _).mpr s
  obtain ⟨g,hg⟩ := ContinuousMap.exists_extension' (c.isClosedEmbedding inj) (⟨y,cy⟩ : C(OnePoint ℕ,ℝ))
  exact ⟨g,congrFun hg ∞,fun n => congrFun hg (n:OnePoint ℕ)⟩

lemma interpolate_c {n : ℕ} {t : ℕ → I} {x : ℕ → Fin n → ℂ} {a : Fin n → ℂ}
    (h : StrictAnti t) (pos : ∀ n, 0 < t n) (lim : Tendsto t atTop (𝓝 0))
    (s : Tendsto x atTop (𝓝 a)) :
    ∃ f : C(I,Fin n → ℂ), f 0 = a ∧ ∀ j, f (t j) = x j := by
  choose r r0 re using fun i => interpolate_real h pos lim
    ((Complex.continuous_re.tendsto _).comp (tendsto_pi_nhds.mp s i))
  choose d d0 im using fun i => interpolate_real h pos lim
    ((Complex.continuous_im.tendsto _).comp (tendsto_pi_nhds.mp s i))
  let f : C(I,Fin n → ℂ) := ⟨fun u i => (r i u : ℂ) + (d i u : ℂ) * Complex.I,by fun_prop⟩
  refine ⟨f,funext fun i => ?_,fun j => funext fun i => ?_⟩
  · simp only [f,ContinuousMap.coe_mk,r0,d0,Complex.re_add_im]
  simp only [f,ContinuousMap.coe_mk,re,im,Function.comp_apply,Complex.re_add_im]

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
theorem mark_test {J : Hall} {X : Type} [TopologicalSpace X] (f : J.Mark → X)
    (h : ∀ s : J.Mark, ∃ U ∈ 𝓝 s, ∀ p : C(I,J.Mark), (∀ i, p i ∈ U) → Continuous (f ∘ p)) :
    Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro s
  obtain ⟨U,u,e⟩ := h s
  obtain ⟨n,t,p,hp,a⟩ := exists_portal s
  have b : ContinuousAt (f ∘ p) (view t s) := by
    intro W hw
    by_contra hn
    have bad : ∃ᶠ z in 𝓝 (view t s), f (p z) ∉ W := not_eventually.mp hn
    obtain ⟨x,l,r⟩ := exists_seq_forall_of_frequently bad
    obtain ⟨v,m,g,k⟩ := exists_seq_strictAnti_tendsto' (show (0:I) < 1 from zero_lt_one)
    obtain ⟨q,q0,y⟩ := interpolate_c m (fun i => (g i).1) k l
    have c := q.continuous.tendsto 0
    rw [q0] at c
    have ev := c.eventually (hp.glass.eventually.and
      (hp.glass.cont.preimage_mem_nhds (show U ∈ 𝓝 (p (view t s)) by rw [a];exact u)))
    have tail := nhdsGT_basis_Ioc_of_exists_gt ⟨(1:I),zero_lt_one⟩
    obtain ⟨d,hd,ok⟩ := tail.eventually_iff.mp (ev.filter_mono nhdsWithin_le_nhds)
    have z (i : I) : Glass p (q (min i d)) ∧ p (q (min i d)) ∈ U := by
      rcases eq_or_lt_of_le (show (0:I) ≤ i from i.prop.1) with rfl|hi
      · simpa [min_eq_left hd.le] using ev.self_of_nhds
      exact ok ⟨lt_min hi hd,min_le_right _ _⟩
    let w : C(I,J.Mark) := ⟨fun i => p (q (min i d)),continuous_iff_continuousAt.mpr
      fun i => (z i).1.cont.comp (f := fun j : I => q (min j d)) (show Continuous (fun j : I => q (min j d)) by fun_prop).continuousAt⟩
    have l' := ((e w (fun i => (z i).2)).tendsto 0).comp k
    have w0 : w 0 = p (view t s) := by change p (q (min 0 d)) = _; rw [min_eq_left hd.le,q0]
    obtain ⟨i,hi,li⟩ := ((l'.eventually (show ∀ᶠ a in 𝓝 ((f ∘ w) 0), a ∈ W by
      rw [Function.comp_apply,w0];exact hw)).and (k.eventually (gt_mem_nhds hd))).exists
    change f (p (q (min (v i) d))) ∈ W at hi
    rw [min_eq_left li.le,y] at hi
    exact r i hi
  have c := hp.target
  rw [a] at c
  exact (b.comp (continuous_view t).continuousAt).congr (c.mono fun _ x => congrArg f x)

end JSP1045.Prym.Fan
#print axioms JSP1045.Prym.Fan.mark_test
