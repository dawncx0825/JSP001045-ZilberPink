import JSP1045.PrymLoopVaryParts

/-! Concatenation, reversal and the deck operation for genuine continuous
families over the closed end of the positive real axis. -/
noncomputable section
set_option maxHeartbeats 190000
namespace JSP1045.Prym.Near.Vary
open Filter _root_.Topology Set unitInterval
open scoped unitInterval

variable {X B : Type} [TopologicalSpace B] {base : X → B} {q : ℂ × I → B} [TopologicalSpace X] {p : C(X,ℂ)} {d : C(X,X)}
  {f g : Strip X}

def slice (r : ℝ) (f : Strip X) (z : Ico 0 r × I) : I → X := f (z.1.val,z.2)

def Safe (p : C(X,ℂ)) (base : X → B) (q : ℂ × I → B) (f : Strip X) : Prop :=
  ∀ᶠ r : ℝ in 𝓝[>] 0, Continuous (Function.uncurry (slice r f)) ∧
    ∀ (ε : Ico 0 r × I) t, p (slice r f ε t) = (ε.1.val:ℂ)^2 ∧
      base (slice r f ε t) = q ((ε.1.val:ℂ)^2,ε.2)

lemma small_Ico {P : ℝ → Prop} (h : ∀ᶠ x in 𝓝[≥] (0:ℝ), P x) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ ε : Ico 0 r, P ε.val := by
  obtain ⟨b,bp,sub⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp h
  filter_upwards [Ioo_mem_nhdsGT bp] with r hr
  exact fun ε => sub ⟨ε.2.1,ε.2.2.trans hr.2⟩

lemma Safe.join (a : Safe p base q f) (b : Safe p base q g)
    (h : Meets f g) : Safe p base q (splice f g) := by
  filter_upwards [a,b,small_Ico h] with r ha hb he
  constructor
  · let F (ε : Ico 0 r × I) : Path (slice r f ε 0) (slice r g ε 0) :=
      ⟨⟨slice r f ε,ha.1.comp (continuous_const.prodMk continuous_id)⟩,rfl,he ε.1 ε.2⟩
    let G (ε : Ico 0 r × I) : Path (slice r g ε 0) (slice r g ε 1) :=
      ⟨⟨slice r g ε,hb.1.comp (continuous_const.prodMk continuous_id)⟩,rfl,rfl⟩
    refine (Path.trans_continuous_family F ha.1 G hb.1).congr ?_
    intro z
    exact Path.trans_apply (F z.1) (G z.1) z.2
  · intro ε t
    unfold slice splice
    split
    · exact ha.2 ε _
    · exact hb.2 ε _

lemma Safe.reverse (a : Safe p base q f) : Safe p base q (backwards f) := by
  filter_upwards [a] with r ha
  exact ⟨ha.1.comp (show Continuous (fun z : (Ico 0 r × I) × I => (z.1,unitInterval.symm z.2)) by fun_prop),
    fun ε t => ha.2 ε _⟩

lemma Safe.deck (a : Safe p base q f) (hd : ∀ x, p (d x) = p x) (hb : ∀ x, base (d x) = base x) : Safe p base q (deckStrip d f) := by
  filter_upwards [a] with r ha
  exact ⟨d.continuous.comp ha.1,fun ε t => ⟨(hd _).trans (ha.2 ε t).1,(hb _).trans (ha.2 ε t).2⟩⟩

@[simp] lemma splice_left (f g : Strip X) (ε : ℝ × I) : splice f g ε 0 = f ε 0 := by
  simp [splice]

@[simp] lemma splice_right (f g : Strip X) (ε : ℝ × I) : splice f g ε 1 = g ε 1 := by
  norm_num [splice]

@[simp] lemma backwards_left (f : Strip X) (ε : ℝ × I) : backwards f ε 0 = f ε 1 := by
  simp [backwards]

@[simp] lemma backwards_right (f : Strip X) (ε : ℝ × I) : backwards f ε 1 = f ε 0 := by
  simp [backwards]

def CentralFixed (f : Strip X) : Prop := ∀ h t, f (0,h) t = f (0,0) t

lemma make_loop (hf : Safe p base q f) (h : Meets f f) (fix : CentralFixed f) :
    ∃ L : Loop p base q, ∀ z t, L.f (z,t) = f (z.1.val,z.2) t := by
  obtain ⟨r,hr,⟨ct,tr⟩,e⟩ := (((eventually_mem_set.mpr self_mem_nhdsWithin : ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ Set.Ioi 0).and (hf.and (small_Ico h)))).exists
  exact ⟨⟨r,hr,⟨_,ct⟩,fun z => (e z.1 z.2).symm,fun z t => (tr z t).1,
    fun z t => (tr z t).2,fix⟩,fun _ _ => rfl⟩

end JSP1045.Prym.Near.Vary
#print axioms JSP1045.Prym.Near.Vary.Safe.join
#print axioms JSP1045.Prym.Near.Vary.make_loop
