import JSP1045.PrymLoopVary
import JSP1045.PrymNearAxis

/-! Inverting relative coordinates along a continuous deformation of
a disk. Holomorphicity is used only at the final end of the deformation. -/
noncomputable section
set_option maxHeartbeats 360000
namespace JSP1045.Prym.Near.Vary
open OAI.NumberTheory.Transcendence Analytic
open Filter Topology Function
open scoped unitInterval
local notation "D" => ℂ × ℂ
variable {X B A : Type} [TopologicalSpace X] [Plots X] [TopologicalSpace B] [Plots B]
    [TopologicalSpace A] [Plots A]
    {τ : B → ℂ} {q : ℂ × I → B} {y : B}

structure Motion (τ : B → ℂ) (q : ℂ × I → B) (y : B) : Prop where
  center : ∀ h, q (0,h) = y
  cont : ∀ h : I, ∀ᶠ z in 𝓝 ((0:ℂ),h), ContinuousAt q z
  time : ∀ h : I, ∀ᶠ z in 𝓝 ((0:ℂ),h), τ (q z) = z.1
  hol : HolAt (fun t => q (t,1)) 0

variable {x : X} {base : X → B} {r : B → A} {p : C(X,ℂ)} {e : X → D} {m : D → ℂ}

theorem moving_inverse (π : Continuous base) (eq : ∀ u, p u = τ (base u))
    (h : Motion τ q (base x)) (ax : HolIsoAt (fun u => (r u,τ u)) (base x))
    (he : HolIsoAt (fun u => (r (base u),e u)) x) (hz : e x = 0)
    (hm : HolAt m 0) (mz : m 0 = 0)
    (tm : ∀ᶠ u in 𝓝 x, p u = m (e u)) :
    ∃ c : LoopChart p base q x, c.inv = e ∧ HolAt (c.lift 1) 0 ∧
      (∀ i : I, ∀ᶠ z in 𝓝 ((0:D),i), p (c.lift z.2 z.1) = m z.1) ∧
      (∀ i : I, ∀ᶠ z in 𝓝 ((0:D),i), base (c.lift z.2 z.1) = q (m z.1,z.2)) := by
  let f := fun u => (r (base u),e u)
  obtain ⟨g,hg,l,b⟩ := he.exists_symm
  let a := fun z : D × I => (m z.1,z.2)
  let v := fun z : D × I => (r (q (a z)),z.1)
  let L := fun (i : I) (z : D) => g (v (z,i))
  have v0 (i : I) : v (0,i) = f x := by simp [v,a,f,mz,h.center,hz]
  have L0 (i : I) : L i 0 = x := (congrArg g (v0 i)).trans l.self_of_nhds
  have ta (i : I) : Tendsto a (𝓝 ((0:D),i)) (𝓝 ((0:ℂ),i)) := by
    have c : ContinuousAt a (0,i) := (hm.continuousAt.comp (x := ((0:D),i)) (f := Prod.fst) continuousAt_fst).prodMk continuousAt_snd
    simpa only [a,mz] using c.tendsto
  have tq (i : I) : Tendsto (q ∘ a) (𝓝 ((0:D),i)) (𝓝 (base x)) := by
    have k := (h.cont i).self_of_nhds.tendsto
    rw [h.center] at k
    exact k.comp (ta i)
  have hr : HolAt r (base x) := ax.holAt.fst
  have tv (i : I) : Tendsto v (𝓝 ((0:D),i)) (𝓝 (f x)) :=
    (hr.continuousAt.tendsto.comp (tq i)).prodMk_nhds (show Tendsto Prod.fst (𝓝 ((0:D),i)) (𝓝 (e x)) by rw [hz]; exact continuousAt_fst)
  have tl (i : I) : Tendsto (g ∘ v) (𝓝 ((0:D),i)) (𝓝 x) := by
    have u : Tendsto g (𝓝 (f x)) (𝓝 (g (f x))) := hg.holAt.continuousAt
    rw [show g (f x) = x from l.self_of_nhds] at u
    exact u.comp (tv i)
  have line (i : I) : ∀ᶠ z in 𝓝 ((0:D),i), f (L z.2 z.1) = v z := (tv i).eventually b
  have clock (i : I) : ∀ᶠ z in 𝓝 ((0:D),i), p (L z.2 z.1) = m z.1 := by
    filter_upwards [(tl i).eventually tm,line i] with z ht h'
    exact ht.trans (congrArg m (congrArg Prod.snd h'))
  refine ⟨⟨L,e,L0,?_,he.holAt.snd.eventually.mono (fun _ a => a.continuousAt),
    fun i => (line i).mono fun _ h' => congrArg Prod.snd h',?_⟩,rfl,?_,clock,?_⟩
  · intro i
    filter_upwards [(ta i).eventually (h.cont i),(tq i).eventually hr.eventually,
      (tv i).eventually hg.holAt.eventually,
      (continuousAt_fst (p := ((0:D),i))).eventually hm.eventually] with z hq hu hv hj
    have w : ContinuousAt a z := (hj.continuousAt.comp continuousAt_fst).prodMk continuousAt_snd
    exact hv.continuousAt.comp ((hu.continuousAt.comp (hq.comp w)).prodMk continuousAt_fst)
  · intro i
    have t : Tendsto Prod.fst (𝓝 (x,i)) (𝓝 x) := continuousAt_fst
    filter_upwards [t.eventually tm,t.eventually l] with z ht hl hp
    change g (r (q (m (e z.1),z.2)),e z.1) = z.1
    rw [← ht,← hp]
    exact hl
  · have hq : HolAt (fun z : D => q (m z,1)) 0 :=
      (show HolAt (fun t => q (t,1)) (m 0) by rw [mz];exact h.hol).comp hm
    have hrv : HolAt r (q (m 0,1)) := by rw [mz,h.center];exact hr
    have hgg : HolAt g (v (0,1)) := by rw [v0];exact hg.holAt
    exact hgg.comp (f := fun z => v (z,1)) ((hrv.comp (f := fun z => q (m z,1)) (x := 0) hq).prodMk regAt_id)
  · intro i
    obtain ⟨k,_,lk,_⟩ := ax.exists_symm
    filter_upwards [((π.tendsto x).comp (tl i)).eventually lk,(tq i).eventually lk,
      line i,clock i,(ta i).eventually (h.time i)] with z u w df ct qt
    have fst : r (base (L z.2 z.1)) = r (q (a z)) := congrArg Prod.fst df
    have snd : τ (base (L z.2 z.1)) = τ (q (a z)) := (eq _).symm.trans (ct.trans qt.symm)
    have pair : (r (base (L z.2 z.1)), τ (base (L z.2 z.1))) =
        (r (q (a z)), τ (q (a z))) := Prod.ext fst snd
    exact u.symm.trans ((congrArg k pair).trans w)

end JSP1045.Prym.Near.Vary
#print axioms JSP1045.Prym.Near.Vary.moving_inverse
