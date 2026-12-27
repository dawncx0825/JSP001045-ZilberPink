import JSP1045.AdeleWeights

/-! A fixed rational unitriangular correction leaves only finitely many
values for the orbit tensor on reduced adelic representatives. -/
noncomputable section
namespace JSP1045.Adelic
open Set Filter Matrix OAI.NumberTheory.Transcendence Groups ClassNumber

variable {ι : Type} {n : Type} [Fintype n] [DecidableEq n]
variable {G : Subgroup (GL n ℂ)} {w : Weight n} {f : GL n ℂ → ℂ}
variable {q : ι → GL n ℂ} {d : ι → n → ℤ}

lemma Reduced.step (b : Reduced q d) (U : Ultrafilter ι)
    (hf : IsHomogeneousInvariant G w f) (l : LocFinite (fun i => f (q i))) :
    ∀ᶠ i in U, ∀ᶠ j in U,
      (w (d i - d j) < 0 → ∀ᶠ k in U, f (q k) = 0) ∧
      (w (d i - d j) = 0 → ∃ z, ∀ᶠ k in U, w (d k) = z) := by
  by_cases hc : ∃ z, ∀ᶠ k in U, w (d k) = z
  · obtain ⟨z,hz⟩ := hc
    filter_upwards [hz] with i hi
    filter_upwards [hz] with j hj
    rw [map_sub,hi,hj,sub_self]
    exact ⟨fun h => (lt_irrefl _ h).elim,fun _ => ⟨z,hz⟩⟩
  refine .of_forall fun i => ?_
  have ne : ∀ᶠ j in U, w (d j) ≠ w (d i) :=
    Ultrafilter.eventually_not.mpr fun h => hc ⟨_,h⟩
  have no : ∀ᶠ j in U, w (d i - d j) < 0 → ∀ᶠ k in U, f (q k) = 0 := by
    by_cases e : ∀ᶠ k in U, f (q k) = 0
    · exact .of_forall fun _ _ => e
    obtain ⟨M,hM⟩ := b.bounded U hf l e
    have avoid : ∀ᶠ j in U, ∀ z ∈ Icc (w (d i)) M, w (d j) ≠ z :=
      (eventually_all_finite (finite_Icc _ _)).mpr fun z _ =>
        Ultrafilter.eventually_not.mpr fun h => hc ⟨z,h⟩
    filter_upwards [avoid,hM] with j hj hj' h
    rw [map_sub] at h
    exact (hj _ ⟨(sub_neg.mp h).le,hj'⟩ rfl).elim
  filter_upwards [ne,no] with j hj hn
  exact ⟨hn,fun h => (hj (sub_eq_zero.mp ((map_sub w _ _).symm.trans h)).symm).elim⟩

lemma eventually_pair {β : Type} [Finite β] (U : Ultrafilter ι)
    {p : β → ι → ι → Prop} (h : ∀ a, ∀ᶠ i in U, ∀ᶠ j in U, p a i j) :
    ∀ᶠ i in U, ∀ᶠ j in U, ∀ a, p a i j :=
  (eventually_all.mpr h).mono fun _ e => eventually_all.mpr e

lemma Reduced.corrected (b : Reduced q d) (U : Ultrafilter ι)
    (P : OrbitPresentation G)
    (disc : ∀ {w : Weight n} {f : GL n ℂ → ℂ}, IsHomogeneousInvariant G w f →
      LocFinite (fun i => f (q i))) :
    ∃ (h : n → ℤ) (v : P.e.idx n → ℂ),
      ∀ᶠ k in U, P.orbitVector (P.correction h (q k) * q k) = v := by
  have e := eventually_pair U fun i =>
    b.step U (P.orbitVector_invariant i) (disc (P.orbitVector_invariant i))
  have t := eventually_pair U fun i => eventually_pair U fun a => eventually_pair U fun c =>
    b.step U (P.transportedSplitting_invariant i a c)
      (disc (P.transportedSplitting_invariant i a c))
  obtain ⟨r,vr,tr⟩ := (e.and t).exists
  obtain ⟨s,vs,ts⟩ := (vr.and tr).exists
  let h := d r - d s
  have v : ∀ᶠ k in U, ∀ i, weight P.e i h < 0 → P.orbitVector (q k) i = 0 := by
    apply eventually_all.mpr
    intro i
    by_cases h' : weight P.e i h < 0
    · exact ((vs i).1 h').mono fun _ a _ => a
    exact .of_forall fun _ a => (h' a).elim
  have u : ∀ᶠ k in U, ∀ i a c, P.splittingWeight i a c h < 0 →
      P.transportedSplitting (q k) (Pi.single i 1) a c = 0 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun a => eventually_all.mpr fun c => ?_
    by_cases h' : P.splittingWeight i a c h < 0
    · exact ((ts i a c).1 h').mono fun _ h _ => h
    exact .of_forall fun _ a => (h' a).elim
  have st (i : P.e.idx n) : ∃ z, ∀ᶠ k in U, P.orbitVector (P.correction h (q k) * q k) i = z := by
    by_cases hi : weight P.e i h = 0
    · exact b.constant U (P.correctedOrbitVector_invariant h i)
        (disc (P.correctedOrbitVector_invariant h i)) ((vs i).2 hi)
    refine ⟨0,?_⟩
    filter_upwards [v,u] with k vk uk
    exact P.correctedOrbitVector_eq_zero h (q k) vk uk i hi
  choose z hz using st
  exact ⟨h,z,(eventually_all.mpr hz).mono fun _ h => funext h⟩

end JSP1045.Adelic
#print axioms JSP1045.Adelic.Reduced.corrected
