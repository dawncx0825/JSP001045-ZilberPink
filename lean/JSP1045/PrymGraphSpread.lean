import JSP1045.PrymGraphGlobal
import JSP1045.PrymGraphRealizes

/-! A de Rham family on a pointed chart is allowed to be compared
with Betti and Hodge structures only at the generic markings. -/
noncomputable section
set_option maxHeartbeats 370000
namespace JSP1045.Prym.Graph
open Matrix Function Set OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems
open scoped ComplexOrder Matrix.Norms.Elementwise
local notation "η" => algebraMap ℚ ℂ
variable {T : Hall} {m n k : Type} [Fintype m] [Fintype n] [Fintype k]
    [DecidableEq m] [DecidableEq n] [DecidableEq k]

def Generic (X : Panel 2 T m) (M : Matrix m k T.A) : Prop :=
  ∀ s, Injective (T.eval s) → ∃ B : Matrix m k ℚ, Injective B.mulVec ∧
    (B.map η).mulVecLin.range = subspace X M s ∧
    (X.fiber s).IsSub (B.map η).mulVecLin.range

theorem spread {X : Panel 2 T m} (sx : X.Sound) (M : Matrix m k T.A)
    (hm : ∀ t, Injective (M.map (T.eval t)).mulVec) (gen : Generic X M) :
    ∀ t, ∃ B : Matrix m k ℚ, Injective B.mulVec ∧
      (B.map η).mulVecLin.range = subspace X M t ∧
      (X.fiber t).IsSub (B.map η).mulVecLin.range := by
  let F (t) := (X.P t).val * M.map (T.eval t)
  have h (t) : Injective (F t).mulVec := minj_mul (mulVec_injective_of_isUnit (X.P t).isUnit) (hm t)
  have c : Continuous F := (Units.continuous_val.comp sx.cont).matrix_mul
    (continuous_matrix fun i j => (Sol.continuous_apply (M i j)).comp T.loc.continuous)
  have d := c.matrix_conjTranspose.matrix_mul c
  have ci : Continuous (fun x => ((F x)ᴴ * F x)⁻¹) := by
    apply continuous_iff_continuousAt.mpr
    intro s
    exact (continuousAt_matrix_inv _ (by
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ ((Matrix.isUnit_iff_isUnit_det _).mp
        (PosDef.conjTranspose_mul_self _ (h s)).isUnit).ne_zero)).comp d.continuousAt
  have cp : Continuous (proj ∘ F) := (c.matrix_mul ci).matrix_mul c.matrix_conjTranspose
  have : Countable (Matrix m k ℚ) := inferInstanceAs (Countable (m → k → ℚ))
  have const := global_const cp (countable_range fun B : Matrix m k ℚ => proj (B.map η))
    (fun t it => by
      obtain ⟨B,b,e,_⟩ := gen t it
      exact ⟨B,proj_eq ((B.injective_mulVec_map_iff η).mpr b) (h t) e⟩)
  have eq (s t) : subspace X M s = subspace X M t := by
    change (F s).mulVecLin.range = (F t).mulVecLin.range
    rw [← proj_range (h s),← proj_range (h t),show proj (F s) = proj (F t) from const s t]
  obtain ⟨a,ia⟩ := T.dense_loc_injective.nonempty
  obtain ⟨B,b,e,_⟩ := gen a ia
  intro t
  refine ⟨B,b,e.trans (eq a t),all_hodge sx ?_ t⟩
  intro u iu
  obtain ⟨D,_,d,w⟩ := gen u iu
  rw [e,eq a u,← d]
  exact w

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.spread
