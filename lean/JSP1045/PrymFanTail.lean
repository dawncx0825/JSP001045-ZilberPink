import JSP1045.PrymFanLine

/-! Restrict eventual data to a closed initial segment and fill in the
endpoint with their prescribed limits. -/
noncomputable section
set_option maxHeartbeats 200000
namespace JSP1045.Prym.Fan
open Filter _root_.Topology Set
open scoped unitInterval
local notation "tail" => 𝓝[>] (0:I)
variable {X : Type} [TopologicalSpace X] {f : I → X} {x : X}

lemma restrict (p : I → Prop) (h : ∀ᶠ i in tail, p i) :
    ∀ᶠ u in tail, ∀ i : I, 0 < i → p (u*i) := by
  obtain ⟨t,ht,e⟩ := (nhdsGT_basis_Ioc_of_exists_gt ⟨(1:I),zero_lt_one⟩).mem_iff.mp h
  filter_upwards [Ioc_mem_nhdsGT ht] with u hu
  intro i hi
  refine e ⟨show (0:ℝ) < (u:ℝ)*(i:ℝ) from mul_pos hu.1 hi,le_trans ?_ hu.2⟩
  exact show (u:ℝ)*(i:ℝ) ≤ u from mul_le_of_le_one_right u.prop.1 i.prop.2

def fill (f : I → X) (x : X) (u i : I) := if i = 0 then x else f (u*i)

lemma fill_pos (u : I) {i : I} (hi : 0 < i) : fill f x u i = f (u*i) := ite_eq_right hi.ne'

lemma fills (c : ∀ᶠ i in tail, ContinuousAt f i) (l : Tendsto f tail (𝓝 x)) :
    ∀ᶠ u in tail, Continuous (fill f x u) := by
  filter_upwards [restrict _ c,eventually_mem_nhdsWithin] with u cu hu
  apply extend
  · apply ContinuousOn.congr (f := fun i => f (u*i)) _ (fun i hi => fill_pos _ hi)
    intro i hi
    exact ((cu i hi).tendsto.comp
      ((continuous_const (y := u)).mul continuous_id).continuousAt).mono_left nhdsWithin_le_nhds
  rw [show fill f x u 0 = x from ite_eq_left rfl]
  exact (l.comp (Bank.Arc.short_r u hu)).congr'
    (eventually_mem_nhdsWithin.mono fun i hi => (fill_pos _ hi).symm)

end JSP1045.Prym.Fan
#print axioms JSP1045.Prym.Fan.fills
