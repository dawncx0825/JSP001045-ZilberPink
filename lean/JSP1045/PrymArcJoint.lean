import JSP1045.PrymArcSamples

/-! A limit along every continuous path in the square with time equal
to the second coordinate can be tested using only paths returning to
the central parameter arbitrarily close to time zero. -/
noncomputable section
namespace JSP1045.Prym.Fan
open Filter Topology Set
open scoped unitInterval
local notation "tail" => 𝓝[>] (0:I)

private lemma extract {t : ℕ → I} (p : ∀ n, 0 < t n) (l : Tendsto t atTop tail) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ StrictAnti (t ∘ k) := by
  have h (n : ℕ) : ∃ m, n < m ∧ t m < t n :=
    ((eventually_gt_atTop n).and
      (l.eventually (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (p n))))).exists
  choose g e d using h
  let k : ℕ → ℕ := Nat.rec 0 fun _ i => g i
  exact ⟨k,strictMono_nat_of_lt_succ (fun n => e (k n)),
    strictAnti_nat_of_succ_lt (fun n => d (k n))⟩

theorem joint_test {X : Type} {F : I × I → X} {L : Filter X} {a : I}
    (c : ∀ f : C(I,I), f 0 = a → (∃ᶠ i in tail, f i = a) →
      Tendsto (fun i => F (f i,i)) tail L) :
    Tendsto F ((𝓝 a) ×ˢ tail) L := by
  intro s hs
  by_contra h
  have f : ∃ᶠ p in ((𝓝 a) ×ˢ tail), F p ∉ s := by
    exact not_eventually.mp h
  obtain ⟨w,hw,e⟩ := exists_seq_forall_of_frequently
    (f.and_eventually (tendsto_snd.eventually eventually_mem_nhdsWithin))
  obtain ⟨q,b,d⟩ := extract (t := Prod.snd ∘ w) (fun i => (e i).2) (tendsto_snd.comp hw)
  let t i := (w (q i)).2
  let x i := if i%2 = 0 then (w (q i)).1 else a
  have lim : Tendsto t atTop tail := (tendsto_snd.comp hw).comp b.tendsto_atTop
  have hx : Tendsto x atTop (𝓝 a) := by
    intro u hu
    change ∀ᶠ i in atTop, x i ∈ u
    filter_upwards [((tendsto_fst.comp hw).comp b.tendsto_atTop).eventually hu] with i hi
    change x i ∈ u
    unfold x
    split
    · exact hi
    exact mem_of_mem_nhds hu
  obtain ⟨g,g0,r⟩ := interpolate (t := t) d (fun n => (e (q n)).2)
    (lim.mono_right nhdsWithin_le_nhds) hx
  have visit : ∃ᶠ i in tail, g i = a := by
    intro no
    obtain ⟨N,hN⟩ := eventually_atTop.1 (lim.eventually no)
    apply hN (2*N+1) (by omega)
    rw [r];simp [x]
  obtain ⟨N,hN⟩ := eventually_atTop.1 (lim.eventually ((c g g0 visit).eventually hs))
  have v : F (g (t (2*N)),t (2*N)) ∈ s := hN _ (by omega)
  rw [r,show x (2*N) = (w (q (2*N))).1 from ite_eq_left (by omega)] at v
  exact (e (q (2*N))).1 v

end JSP1045.Prym.Fan
#print axioms JSP1045.Prym.Fan.joint_test
