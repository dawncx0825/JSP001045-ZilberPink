import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.UnitInterval

/-! Interpolate any converging sequence in the unit interval at a
prescribed sequence of strictly decreasing positive times. -/
noncomputable section
namespace JSP1045.Prym.Fan
open Filter Topology Set
open scoped unitInterval OnePoint
local notation "tail" => 𝓝[>] (0:I)

lemma interpolate {t x : ℕ → I} {a : I} (h : StrictAnti t)
    (pos : ∀ n, 0 < t n) (lim : Tendsto t atTop (𝓝 0)) (s : Tendsto x atTop (𝓝 a)) :
    ∃ f : C(I,I), f 0 = a ∧ ∀ n, f (t n) = x n := by
  let e : OnePoint ℕ → I := OnePoint.rec 0 t
  have c : Continuous e := (OnePoint.continuous_iff_from_nat _).mpr lim
  have inj : Function.Injective e := by
    intro i j
    induction i using OnePoint.rec <;> induction j using OnePoint.rec
    · exact fun _ => rfl
    · exact fun eq => False.elim ((pos _).ne eq)
    · exact fun eq => False.elim ((pos _).ne' eq)
    exact fun eq => congrArg _ (h.injective eq)
  let y : OnePoint ℕ → I := OnePoint.rec a x
  have cy : Continuous y := (OnePoint.continuous_iff_from_nat _).mpr s
  let u : C(OnePoint ℕ,ℝ) := ⟨_,continuous_subtype_val.comp cy⟩
  obtain ⟨g,hg⟩ := ContinuousMap.exists_extension' (c.isClosedEmbedding inj) u
  let f : C(I,I) := ⟨_,continuous_projIcc (h := (zero_le_one : (0:ℝ) ≤ 1)) |>.comp g.continuous⟩
  have read (j : OnePoint ℕ) : f (e j) = y j := by
    have z : g (e j) = (y j : ℝ) := congrFun hg j
    change projIcc (0:ℝ) 1 zero_le_one (g (e j)) = _
    rw [z]
    simp
  exact ⟨f,read ∞,fun n => read (n:OnePoint ℕ)⟩

end JSP1045.Prym.Fan
#print axioms JSP1045.Prym.Fan.interpolate
