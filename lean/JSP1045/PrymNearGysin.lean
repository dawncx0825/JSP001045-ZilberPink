import OAI.NumberTheory.Transcendence.Geo.Cycle.Disk
import OAI.NumberTheory.Transcendence.Geo.Betti.Trace
import OAI.NumberTheory.Transcendence.Geo.Betti.ExciseCup

/-! A two-component semistable degeneration. For the first component the
clock supplies a global class of residue one away from the second component.
For the second, the compact first component detects its fundamental class.
This avoids any choice of a basis of the graph of vanishing circles. -/

noncomputable section
set_option maxHeartbeats 300000
namespace JSP1045.Prym.Near
open Set Function Filter Topology
open OAI.NumberTheory.Transcendence Betti Analytic

variable {X A Y : Type} [TopologicalSpace X] [TopologicalSpace A] [TopologicalSpace Y]
    [Plots X] [Plots A] {B : Set X} {s : Set A}

omit [Plots A] in
private lemma forget_π {U V : Set A} (e : U ⊆ V) (x : subH ℚ V 2) :
    πH ℚ (subVal U) 2 (subForget ℚ e 2 x) = πH ℚ (subVal V) 2 x := by
  unfold subForget
  erw [πH_subPull,pullH_id]
  rfl

lemma gysin_nonzero [TracePurity] [CompactSpace A] (hB : PureSupport 1 B)
    (ha : BettiRegular A) (dim : PureDim A 1) (j : C(A,X))
    (hf : s.Finite) (hne : s.Nonempty) (ht : Transverse 1 s B j) :
    πH ℚ (subVal Bᶜ) 2 (theta ℚ 1 B) ≠ 0 := by
  classical
  let := hf.fintype
  have : Nonempty s := hne.to_subtype
  have hp : ∀ x ∈ s, PureSupport 1 ({x} : Set A) :=
    fun x _ => .singleton ha (dim x)
  have hs := PureSupport.of_finite_singleton ha hf hp
  have e : compactTrace ℚ A 1 (πH ℚ (subVal sᶜ) 2 (theta ℚ 1 s)) = Fintype.card s := by
    rw [theta_finite ℚ ha hp,map_sum,map_sum]
    calc
      _ = ∑ _x : s, (1 : ℚ) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        erw [forget_π]
        exact compactTrace_theta ℚ ha dim x.val
      _ = _ := by simp
  intro h
  have g := congrArg (pullH ℚ j 2) h
  erw [← πH_subPull j ht.compl,hs.subPull_theta ℚ hB ht,map_zero] at g
  rw [g,map_zero] at e
  exact (Nat.cast_ne_zero.mpr Fintype.card_ne_zero : (Fintype.card s : ℚ) ≠ 0) e.symm

lemma residue_scalar [Purity] (hB : PureSupport 1 B) [PathConnectedSpace B]
    (x : subH ℚ Bᶜ 2) : ∃ c : ℚ, x = c • theta ℚ 1 B := by
  obtain ⟨y,rfl⟩ := (hB.thom_bijective ℚ (zero_add (2 * ((1:ℕ):ℤ)))).2 x
  obtain ⟨c,rfl⟩ := constClass_bijective.2 y
  refine ⟨c,?_⟩
  rw [← hB.thom_one,← map_smul,← constClass_smul]
  simp

lemma extend_across_last [Purity] (hB : PureSupport 1 B) [PathConnectedSpace B]
    (h : πH ℚ (subVal Bᶜ) 2 (theta ℚ 1 B) ≠ 0) :
    Surjective (pullH ℚ (subVal Bᶜ) 1) := by
  intro x
  apply (exact_pullH_δH ℚ _ (show (1:ℤ)+1=2 by decide) x).mp
  obtain ⟨c,hc⟩ := residue_scalar hB (δH ℚ (subVal Bᶜ) (show (1:ℤ)+1=2 by decide) x)
  have h0 := congrArg (πH ℚ (subVal Bᶜ) 2) hc
  rw [πH_δH,map_smul] at h0
  rw [hc,(smul_eq_zero.mp h0.symm).resolve_right h,zero_smul]

private lemma pull_const_zero {U : Type} [TopologicalSpace U] (f : C(Y,U))
    (u : U) (hu : ∀ y, f y = u) (x : cohom ℚ U 1) : pullH ℚ f 1 x = 0 := by
  have e : f = (ContinuousMap.const Unit u).comp (ContinuousMap.const Y ()) :=
    ContinuousMap.ext hu
  have := cohom_subsingleton_unit (A := ℚ) (i := 1) (by decide)
  rw [e,pullH_comp_apply,Subsingleton.elim (pullH ℚ (ContinuousMap.const Unit u) 1 x) 0,map_zero]

/-- Extend across the smooth part of one component, preserving the given
restriction to any fiber where the clock is a nonzero constant. -/
lemma extend_across_first [Purity] (hB : PureSupport 1 B) [PathConnectedSpace B]
    (p : C(X,Cn 1)) (hp : MapsTo p Bᶜ {0}ᶜ)
    (hn : ∀ b ∈ B, NormalCoord B b p)
    (k : C(Y,(Bᶜ : Set X))) (t : Cn 1) (ht : t ≠ 0) (he : ∀ y, p (k y) = t)
    (x : cohom ℚ (Bᶜ : Set X) 1) :
    ∃ y : cohom ℚ X 1, pullH ℚ ((subVal Bᶜ).comp k) 1 y = pullH ℚ k 1 x := by
  let d : (1:ℤ)+1 = 2 := by decide
  have h : πH ℚ (subVal ({0}ᶜ : Set (Cn 1))) 2 (stdTheta ℚ 1) = 0 :=
    (cohom_subsingleton_contractible (by decide)).allEq .. 
  obtain ⟨u,hu⟩ := (exact_δH_πH ℚ _ d _).mp h
  obtain ⟨c,hc⟩ := residue_scalar hB (δH ℚ (subVal Bᶜ) d x)
  let z := pullH ℚ (subMap p hp) 1 u
  have hz : δH ℚ (subVal Bᶜ) d z = theta ℚ 1 B := by
    unfold z
    rw [← subPull_δH,hu]
    exact hB.subPull_stdTheta ℚ p hp hn
  have h0 : δH ℚ (subVal Bᶜ) d (x - c • z) = 0 := by rw [map_sub,map_smul,hz,hc,sub_self]
  obtain ⟨y,hy⟩ := (exact_pullH_δH ℚ _ d _).mp h0
  have hk : pullH ℚ k 1 z = 0 := by
    unfold z
    rw [← pullH_comp_apply]
    exact pull_const_zero _ ⟨t,ht⟩ (fun a => Subtype.ext (he a)) _
  exact ⟨y, by rw [pullH_comp_apply,hy,map_sub,map_smul,hk,smul_zero,sub_zero]⟩

end JSP1045.Prym.Near
#print axioms JSP1045.Prym.Near.gysin_nonzero
#print axioms JSP1045.Prym.Near.extend_across_first
#print axioms JSP1045.Prym.Near.extend_across_last
