import JSP1045.PrymAxisFixed
import JSP1045.PrymDivGraphPanel
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! A continuous family of full-rank complex columns with rational
column spaces has one fixed column space on a connected base. The
rational bases need not be marked continuously. -/
noncomputable section
set_option maxHeartbeats 320000
namespace JSP1045.Prym.Graph
open Matrix Function Filter _root_.Topology Set
open OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems
open scoped ComplexOrder Matrix Matrix.Norms.Elementwise
local notation "η" => algebraMap ℚ ℂ
variable {m k : Type} [Fintype m] [Fintype k] [DecidableEq k]
    {A B : Matrix m k ℂ}

def proj (A : Matrix m k ℂ) := A * (Aᴴ * A)⁻¹ * Aᴴ

lemma proj_star (A : Matrix m k ℂ) : (proj A)ᴴ = proj A := by
  simp only [proj,conjTranspose_mul,conjTranspose_nonsing_inv,
    conjTranspose_conjTranspose,Matrix.mul_assoc]

lemma proj_self (i : Injective A.mulVec) : proj A * A = A := by
  have g := (PosDef.conjTranspose_mul_self A i).isUnit
  rw [proj,Matrix.mul_assoc,Matrix.mul_assoc,Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp g),Matrix.mul_one]

lemma proj_mul (i : Injective A.mulVec) (h : B.mulVecLin.range ≤ A.mulVecLin.range) :
    proj A * B = B := by
  obtain ⟨D,d⟩ := mat_range_lift h
  rw [← d,← Matrix.mul_assoc,proj_self i]

lemma proj_eq (i : Injective A.mulVec) (j : Injective B.mulVec)
    (h : A.mulVecLin.range = B.mulVecLin.range) : proj A = proj B := by
  have f (X Y : Matrix m k ℂ) (p : proj X * Y = Y) : proj X * proj Y = proj Y := by
    unfold proj at *
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,p]
  have e := congrArg Matrix.conjTranspose (f B A (proj_mul j h.le))
  rw [conjTranspose_mul,proj_star,proj_star] at e
  exact e.symm.trans (f A B (proj_mul i h.ge))

lemma proj_range (i : Injective A.mulVec) : (proj A).mulVecLin.range = A.mulVecLin.range := by
  apply le_antisymm
  · rw [proj,Matrix.mul_assoc,mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  · conv_lhs => rw [← proj_self i,mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _

theorem constant_graph {X : Type} [TopologicalSpace X] [PreconnectedSpace X] {F : X → Matrix m k ℂ}
    (c : Continuous F) (h : ∀ x, Injective (F x).mulVec)
    (r : ∀ x, ∃ D : Matrix m k ℚ, Injective D.mulVec ∧ (D.map η).mulVecLin.range = (F x).mulVecLin.range)
    (x y : X) : (F x).mulVecLin.range = (F y).mulVecLin.range := by
  have a := c.matrix_conjTranspose.matrix_mul c
  have ci : Continuous (fun x => ((F x)ᴴ * F x)⁻¹) := by
    apply continuous_iff_continuousAt.mpr
    intro s
    exact (continuousAt_matrix_inv _ (by
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ ((Matrix.isUnit_iff_isUnit_det _).mp (PosDef.conjTranspose_mul_self _ (h s)).isUnit).ne_zero)).comp a.continuousAt
  have cp : Continuous (proj ∘ F) := (c.matrix_mul ci).matrix_mul c.matrix_conjTranspose
  have sub : (proj ∘ F) '' univ ⊆ range (fun D : Matrix m k ℚ => proj (D.map η)) := by
    rintro _ ⟨s,_,rfl⟩
    obtain ⟨D,j,p⟩ := r s
    exact ⟨D,proj_eq ((D.injective_mulVec_map_iff η).mpr j) (h s) p⟩
  have : Countable (Matrix m k ℚ) := inferInstanceAs (Countable (m → k → ℚ))
  have e := (Set.countable_range _).isTotallyDisconnected _ sub
    (isPreconnected_univ.image _ cp.continuousOn)
  have w : proj (F x) = proj (F y) := e ⟨x,mem_univ _,rfl⟩ ⟨y,mem_univ _,rfl⟩
  rw [← proj_range (h x),← proj_range (h y),w]

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.constant_graph
