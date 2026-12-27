import JSP1045.PrymDivClockLift
import OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedFlagFrames

/-! An elementary filtration computation for a curve tensor a
two-dimensional clock of Hodge grades one and zero, twisted by one. -/
noncomputable section
namespace JSP1045.Prym.Boundary.Block
open Matrix Function OAI.NumberTheory.Transcendence Groups IteratedPeriods
local notation "I₂" => Fin 2
variable {n m : Type} [Fintype n] [Fintype m] [DecidableEq n]
    (g : n → ℤ) (d : I₂ → ℤ)

def twist (g : n → ℤ) (d : I₂ → ℤ) (i : n × I₂) : ℤ := g i.1 + d i.2 - 1

lemma twist_one (hi : ∀ i, g i ≤ 1) (a : d 0 = 1) (b : d 1 = 0)
    (z : n × I₂ → ℂ) : z ∈ standardFiltration (twist g d) 1 ↔
    ∃ x ∈ standardFiltration g 1, z = vecTensor x (Pi.single 0 1) := by
  constructor
  · intro hz
    refine ⟨fun i => z (i,0),fun i h => hz (i,0) ?_,?_⟩
    · simp [twist,a,h]
    funext ⟨i,j⟩
    fin_cases j
    · simp [vecTensor_apply]
    · have h : z (i,1) = 0 := hz (i,1) (by unfold twist; dsimp; rw [b]; have := hi i; omega)
      simpa [vecTensor_apply] using h
  · rintro ⟨x,hx,rfl⟩ ⟨i,j⟩ h
    fin_cases j
    · simp [twist,a] at h
      simp [vecTensor_apply,hx i h]
    · simp [vecTensor_apply]

lemma twist_two (hi : ∀ i, g i ≤ 1) (a : d 0 = 1) (b : d 1 = 0) :
    standardFiltration (twist g d) 2 = ⊥ := by
  apply bot_unique
  intro x hx
  rw [Submodule.mem_bot]
  funext ⟨i,j⟩
  apply hx
  have h : d j ≤ 1 := by fin_cases j <;> simp [a,b]
  unfold twist; dsimp; have := hi i; omega

omit [Fintype n] [DecidableEq n] in
lemma twist_zero (lo : ∀ i, 0 ≤ g i) (a : d 0 = 1) (x : n → ℂ) :
    vecTensor x (Pi.single 0 1) ∈ standardFiltration (twist g d) 0 := by
  rintro ⟨i,j⟩ h
  fin_cases j
  · simp [twist,a,not_lt_of_ge (lo i)] at h
  · simp [vecTensor_apply]

variable (C : GL n ℂ) (U : Matrix m (n × I₂) ℂ)
    (r : (n → ℂ) →ₗ[ℂ] (m → ℂ))
    (ur : ∀ x, U *ᵥ vecTensor x (Pi.single 0 1) = r (C.val *ᵥ x))

omit [Fintype m] in
include ur in
theorem twist_flags (lo : ∀ i, 0 ≤ g i) (hi : ∀ i, g i ≤ 1)
    (a : d 0 = 1) (b : d 1 = 0) (onto : Surjective r) :
    (standardFiltration (twist g d) 0).map U.mulVecLin = ⊤ ∧
    (standardFiltration (twist g d) 2).map U.mulVecLin = ⊥ ∧
    (standardFiltration (twist g d) 1).map U.mulVecLin =
      ((standardFiltration g 1).map C.val.mulVecLin).map r := by
  refine ⟨top_unique ?_,by rw [twist_two g d hi a b,Submodule.map_bot],?_⟩
  · intro y _
    obtain ⟨t,rfl⟩ := onto y
    obtain ⟨x,rfl⟩ := msurj_gl C t
    exact ⟨_,twist_zero g d lo a x,ur x⟩
  ext y
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨x,hx,rfl⟩ := (twist_one g d hi a b z).mp hz
    exact ⟨_,⟨x,hx,rfl⟩,(ur x).symm⟩
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨_,(twist_one g d hi a b _).mpr ⟨x,hx,rfl⟩,ur x⟩

end JSP1045.Prym.Boundary.Block
#print axioms JSP1045.Prym.Boundary.Block.twist_flags
