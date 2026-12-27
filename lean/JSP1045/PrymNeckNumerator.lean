import JSP1045.PrymNeckProfile

/-! Analytic invariant functions form a ring. This avoids repeated
neighbourhood intersections for the direction terms of the pencil. -/
noncomputable section
namespace JSP1045.Prym.Neck
open Filter Topology
local notation "D" => ℂ × ℂ

def invariants : Subring (D → ℂ) where
  carrier := {f | AnalyticAt ℂ f 0 ∧ ∀ᶠ z in 𝓝 (0:D), f z.swap = f z}
  one_mem' := ⟨analyticAt_const,.of_forall fun _ => rfl⟩
  zero_mem' := ⟨analyticAt_const,.of_forall fun _ => rfl⟩
  neg_mem' := by
    intro f h
    exact ⟨h.1.neg,h.2.mono fun _ e => congrArg Neg.neg e⟩
  add_mem' := by
    intro f g h k
    exact ⟨h.1.add k.1,(h.2.and k.2).mono fun _ e => congrArg₂ (·+·) e.1 e.2⟩
  mul_mem' := by
    intro f g h k
    exact ⟨h.1.mul k.1,(h.2.and k.2).mono fun _ e => congrArg₂ (·*·) e.1 e.2⟩

def time (z : D) := z.1 * z.2

lemma time_mem : time ∈ invariants :=
  ⟨analyticAt_fst.mul analyticAt_snd,.of_forall fun z => mul_comm z.2 z.1⟩

lemma time_comp {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) : f ∘ time ∈ invariants :=
  ⟨(show AnalyticAt ℂ f (time 0) by simpa [time] using hf).comp time_mem.1,
    time_mem.2.mono fun _ h => congrArg f h⟩

variable {ι : Type} [Fintype ι] (k a d : D → ℂ) (b c : ι → D → ℂ)

def numerator : D → ℂ := k * (a - time*d - time^2 * ∑ i, c i * b i)

lemma numerator_mem (hk : k ∈ invariants) (ha : a ∈ invariants) (hd : d ∈ invariants)
    (hb : ∀ i, b i ∈ invariants) (hc : ∀ i, c i ∈ invariants) :
    numerator k a d b c ∈ invariants :=
  invariants.mul_mem hk (invariants.sub_mem (invariants.sub_mem ha
    (invariants.mul_mem time_mem hd)) (invariants.mul_mem (invariants.pow_mem time_mem 2)
      (invariants.sum_mem fun i _ => invariants.mul_mem (hc i) (hb i))))

lemma central_value (s : D → ℂ) (x : ℂ) :
    regular (coeff (numerator k a d b c) s) (x,0) =
      k (x,0) * a (x,0) * fderiv ℂ s (x,0) (1,0) := by
  rw [regular_axis]
  simp [coeff,numerator,time]

lemma zero_residue (s : D → ℂ) (h : a 0 = 0) : coeff (numerator k a d b c) s 0 = 0 := by
  simp [coeff,numerator,time,h]

end JSP1045.Prym.Neck
#print axioms JSP1045.Prym.Neck.numerator_mem
#print axioms JSP1045.Prym.Neck.central_value
