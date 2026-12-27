import JSP1045.PieceBound

/-! A finite family of measurements, whose coefficients are constant
along paths on the marking cover, controls the whole period matrix. -/
noncomputable section
namespace JSP1045.PanelGrowth

open Set _root_.Topology Filter Matrix
open scoped unitInterval
open OAI.NumberTheory.Transcendence Geo
open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi.GrowthData

variable {H : Hall} {V : Set H.Pt} {n m : Type} [Fintype n] [Fintype m]
  [DecidableEq n] {P : H.Mark → GL n ℂ}

def Maj {T : Type} [SACoord T] (f : T → ℂ) : Prop :=
  ∃ g : T → ℝ, SA univ g ∧ ∀ x, ‖f x‖ ≤ g x

def matrixCost (L : Matrix n m ℂ) := 1 + ∑ i, ∑ _j : n, ∑ k, ‖L i k‖

theorem piece_matrix (r : V → Matrix m n ℂ)
    (h : ∀ i j, Maj (fun t => r t i j))
    (L : (H.loc ⁻¹' V) → Matrix n m ℂ)
    (flat : ∀ q : C(I,(H.loc ⁻¹' V)), L (q 0) = L (q 1))
    (eq : ∀ t, (P t.val).val = L t * r ⟨H.loc t.val,t.prop⟩) :
    PieceBound H V (frameSize P) := by
  choose g sg hg using h
  have ng (i j t) := (norm_nonneg _).trans (hg i j t)
  let G (t) := 1 + ∑ i, ∑ j, g i j t
  have G1 (t) : 1 ≤ G t := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => ng i j t)
  have le (i j t) : ‖r t i j‖ ≤ G t := by
    refine (hg i j t).trans (le_trans ?_ (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1)))
    exact (Finset.single_le_sum (f := fun j => g i j t) (fun _ _ => ng _ _ _)
      (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, g i j t)
        (fun i _ => Finset.sum_nonneg fun j _ => ng i j t) (Finset.mem_univ i))
  refine ⟨G,by unfold G; sadef,fun t => zero_le_one.trans (G1 t),?_⟩
  intro S _ _ _ x cx _ hx
  let z : S → H.loc ⁻¹' V := fun t => ⟨x t,hx t⟩
  have cz : Continuous z := cx.subtype_mk _
  have fin := finite_of_path (L ∘ z) (fun q => flat ((⟨z,cz⟩ : C(S,_)).comp q))
  obtain ⟨C,hC⟩ := (fin.image matrixCost).bddAbove
  refine ⟨max C 0,le_max_right _ _,fun t => ?_⟩
  let y : V := ⟨H.loc (x t),hx t⟩
  have l : matrixCost (L (z t)) ≤ C := hC ⟨_,mem_range_self t,rfl⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (l.trans (le_max_left _ _))
    (zero_le_one.trans (G1 y)))
  change frameSize P (z t).val ≤ _
  rw [frameSize,eq,matrixCost,add_mul,one_mul,Finset.sum_mul]
  refine add_le_add (G1 _) (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Matrix.mul_apply,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (le k j y) (norm_nonneg _)

end JSP1045.PanelGrowth
#print axioms JSP1045.PanelGrowth.piece_matrix
