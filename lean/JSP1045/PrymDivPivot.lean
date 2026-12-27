import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.Germs
import OAI.NumberTheory.Transcendence.Shared.Matrix.Shift

/-! Filtered elementary modification of an integral period matrix.
The pivot is a lifted residue relation with smallest Hodge degree.
All matrix entries are in the original ring, with a common power
of the time parameter recorded separately. -/
noncomputable section
set_option maxHeartbeats 110000
namespace JSP1045.Prym.Lattice
open Matrix Filter Topology
open OAI.NumberTheory.Transcendence OAI.AlgebraicGeometry.ZilberPink
open Coefficients FlagGeneration.LogLattice
open scoped Matrix.Norms.Operator

variable {A n : Type} [CommRing A] [DecidableEq n] [Fintype n]
    {t : A} {σ : A →+* ℂ} {e : ℂ → A →+* ℂ} {κ : n → ℤ}

structure Axis (t : A) (σ : A →+* ℂ) (e : ℂ → A →+* ℂ) : Prop where
  zero : σ t = 0
  time : ∀ᶠ z in high, e z t = q z
  regular : ∀ a, Reg (fun z => e z a) (σ a)

omit [DecidableEq n] in
lemma Axis.matrix (u : Axis t σ e) (M : Matrix n n A) :
    Reg (fun z => M.map (e z)) (M.map σ) := Reg.mat fun _ _ => u.regular _

def Saturated (σ : A →+* ℂ) (R : Matrix n n ℂ) : Prop :=
  ∀ v : n → A, R *ᵥ (σ ∘ v) = 0 → σ ∘ v = 0

omit [DecidableEq n] in
lemma Saturated.mat {R : Matrix n n ℂ} (s : Saturated σ R) {B : Matrix n n A}
    (h : R * B.map σ = 0) : B.map σ = 0 := by
  ext i j
  have e : R *ᵥ (σ ∘ B.col j) = 0 := funext fun k => congrArg (fun M => M k j) h
  exact congrFun (s _ e) i

lemma Saturated.unit {R : Matrix n n ℂ} (h : IsUnit R) : Saturated σ R :=
  fun _ e => (Matrix.mulVec_injective_iff_isUnit.mpr h) (e.trans (Matrix.mulVec_zero _).symm)

def pivot (t : A) (j : n) (v : n → A) := (t • (1 : Matrix n n A)).updateCol j v

lemma pivot_det (t : A) (j : n) (v : n → A) :
    (pivot t j v).det = t^(Fintype.card n - 1) * v j := by
  rw [pivot,det_updateCol_smul_left]
  congr 1
  simpa [one_apply] using det_updateCol_sum (1 : Matrix n n A) j v

theorem find_pivot (κ : n → ℤ) {R : Matrix n n ℂ}
    (nonsat : ¬ Saturated σ R) (ht : σ t = 0) :
    ∃ (j : n) (v : n → A), σ (v j) ≠ 0 ∧ ShiftGE κ κ 0 (pivot t j v) ∧
      R * (pivot t j v).map σ = 0 := by
  classical
  unfold Saturated at nonsat
  push Not at nonsat
  obtain ⟨v,hv,ne⟩ := nonsat
  let S := Finset.univ.filter fun i => σ (v i) ≠ 0
  have h : S.Nonempty := by
    obtain ⟨j,hj⟩ := Function.ne_iff.mp ne
    exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  obtain ⟨j,hj,min⟩ := S.exists_min_image κ h
  let w := fun i => if κ j ≤ κ i then v i else 0
  have eq (i) : σ (w i) = σ (v i) := by
    dsimp only [w]
    split
    · rfl
    · rename_i hn
      rw [map_zero]
      exact (not_not.mp fun ng => hn (min i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ng⟩))).symm
  refine ⟨j,w,by rw [eq];exact (Finset.mem_filter.mp hj).2,?_,?_⟩
  · intro i k lt
    by_cases ek : k = j
    · subst k
      rw [pivot,updateCol_self]
      exact ite_eq_right (by omega)
    rw [pivot,updateCol_ne ek,Matrix.smul_apply,ShiftGE.one (d := κ) lt,smul_zero]
  ext i k
  by_cases ek : k = j
  · subst k
    simp only [mul_apply,map_apply,pivot,updateCol_self,eq]
    exact congrFun hv i
  · simp [mul_apply,pivot,updateCol_ne ek,ht]

def change (e : ℂ → A →+* ℂ) (D : Matrix n n A) (m : ℕ)
    (P : ℂ → Matrix n n ℂ) (z : ℂ) :=
  (q z ^ m)⁻¹ • (P z * D.map (e z))

lemma change_one (e : ℂ → A →+* ℂ) (P : ℂ → Matrix n n ℂ) : change e 1 0 P = P := by
  funext z
  simp [change]

omit [DecidableEq n] in
lemma change_comp (e : ℂ → A →+* ℂ) (D B : Matrix n n A) (m l : ℕ)
    (P : ℂ → Matrix n n ℂ) :
    change e B l (change e D m P) = change e (D*B) (m+l) P := by
  funext z
  rw [change,change,change,pow_add,_root_.mul_inv_rev,← smul_smul]
  rw [Matrix.smul_mul,Matrix.map_mul,mul_assoc]

theorem divide (u : Axis t σ e) {F : ℂ → Matrix n n ℂ} {R : Matrix n n ℂ}
    (r : Reg F R) {B : Matrix n n A} (hz : R * B.map σ = 0) :
    Ext (change e B 1 F) := by
  apply Reg.cancel
  rw [← hz]
  refine (r.mul (u.matrix B)).congr (.of_forall fun z => ?_)
  change F z * B.map (e z) = q z • ((q z ^ 1)⁻¹ • (F z * B.map (e z)))
  rw [pow_one,smul_inv_smul₀ (q_ne z)]

end JSP1045.Prym.Lattice
#print axioms JSP1045.Prym.Lattice.find_pivot
#print axioms JSP1045.Prym.Lattice.divide
