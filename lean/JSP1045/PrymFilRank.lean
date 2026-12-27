import JSP1045.PrymDivGraphHodge

/-! The ranks of a two-step mixed Hodge filtration are determined by
its weight filtration. This avoids any hypothesis on the size of an
inertia cokernel. The dimension calculation adapts the opposition
argument of PeriodRelations.Adelic.Polarization.MixedLoci. -/
noncomputable section
namespace JSP1045.Prym.TwoStep
open Matrix Module Filter _root_.Topology
open OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems

variable {n : Type} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
private lemma conj_rank (D : Submodule ℂ (n → ℂ)) :
    finrank ℂ (conjSub D) = finrank ℂ D := by
  let e : (n → ℂ) ≃ₗ[ℝ] (n → ℂ) := starLinearEquiv ℝ
  let d : conjSub D ≃ₗ[ℝ] D := e.ofSubmodule' (D.restrictScalars ℝ)
  have := d.finrank_eq
  rw [← finrank_mul_finrank ℝ ℂ, ← finrank_mul_finrank ℝ ℂ D, Complex.finrank_real_complex] at this
  omega

private lemma balance (M : MHS n) (w p q : ℤ) (e : p + q = w + 1) :
    finrank ℂ ↥(M.W w ⊓ M.F p) + finrank ℂ ↥(M.W w ⊓ M.F q) + finrank ℂ (M.W (w-1)) =
    finrank ℂ ↥(M.W (w-1) ⊓ M.F p) + finrank ℂ ↥(M.W (w-1) ⊓ M.F q) + finrank ℂ (M.W w) := by
  let V := M.W (w-1)
  let U := M.W w
  let X := M.F p
  let Y := conjSub (M.F q)
  have le : V ≤ U := M.opposed.monoW (by omega)
  have eq : (V ⊔ (U ⊓ X)) ⊔ (V ⊔ (U ⊓ Y)) = U := by
    rw [← sup_assoc, sup_eq_left.mpr (le_sup_left (a := V) (b := U ⊓ X))]
    exact le_antisymm (sup_le (sup_le le inf_le_left) inf_le_left) (M.opposed.spanning _ _ _ e)
  have meet : (V ⊔ (U ⊓ X)) ⊓ (V ⊔ (U ⊓ Y)) = V :=
    le_antisymm (M.opposed.disjoint _ _ _ e) (le_inf le_sup_left le_sup_left)
  have d := Submodule.finrank_sup_add_finrank_inf_eq (V ⊔ (U ⊓ X)) (V ⊔ (U ⊓ Y))
  rw [eq,meet] at d
  have dx := Submodule.finrank_sup_add_finrank_inf_eq V (U ⊓ X)
  have dy := Submodule.finrank_sup_add_finrank_inf_eq V (U ⊓ Y)
  rw [← inf_assoc, inf_of_le_left le] at dx dy
  have cy (u) : finrank ℂ ↥(M.W u ⊓ M.F q) = finrank ℂ ↥(M.W u ⊓ Y) := by
    rw [← conj_rank, OrderIso.map_inf, M.conjSub_W]
  rw [cy w, cy (w-1)]
  linarith only [d,dx,dy]

lemma formula {M : MHS n} (lo : M.F 0 = ⊤) (hi : M.F 2 = ⊥) :
    2 * finrank ℂ (M.F 1) + finrank ℂ (M.W 0) + finrank ℂ (M.W 1) =
    2 * finrank ℂ (n → ℂ) := by
  obtain ⟨b,t⟩ := Graph.weights lo hi
  have a := balance M 0 1 0 rfl
  have c := balance M 1 1 1 rfl
  have d := balance M 2 1 2 rfl
  rw [show (0 : ℤ)-1 = -1 by decide,lo,b,inf_top_eq,bot_inf_eq,bot_inf_eq] at a
  rw [show (1 : ℤ)-1 = 0 by decide] at c
  rw [show (2 : ℤ)-1 = 1 by decide,t,hi,top_inf_eq,top_inf_eq,inf_bot_eq,finrank_top] at d
  simp only [finrank_bot] at a d
  omega

variable {H : Hall} (X : Panel 2 H n)
    (lo : ∀ s, (X.fiber s).F 0 = ⊤) (hi : ∀ s, (X.fiber s).F 2 = ⊥)

include lo hi in
lemma rank (p : ℤ) (s t : H.Mark) :
    finrank ℂ ((X.fiber s).F p) = finrank ℂ ((X.fiber t).F p) := by
  by_cases a : p ≤ 0
  · have h (u) := top_unique ((lo u).ge.trans ((X.fiber u).opposed.antiF a))
    rw [h,h]
  by_cases b : 2 ≤ p
  · have h (u) := bot_unique (((X.fiber u).opposed.antiF b).trans (hi u).le)
    rw [h,h]
  rw [show p = 1 by omega]
  have e := formula (lo s) (hi s)
  rw [X.weight s t] at e
  have := formula (lo t) (hi t)
  omega

include lo hi in
lemma griff : X.Griff := by
  intro g i v w d h
  by_cases a : i ≤ 1
  · apply (X.fiber _).opposed.antiF (show i-1 ≤ 0 by omega)
    rw [lo]
    trivial
  have z : v =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [h] with t m
    have k := (X.fiber (g.pt t)).opposed.antiF (show 2 ≤ i by omega) m
    rwa [hi,Submodule.mem_bot] at k
  have dz := d.congr_of_eventuallyEq z.symm
  rw [dz.unique (hasDerivAt_const _ _)]
  exact zero_mem _

end JSP1045.Prym.TwoStep
#print axioms JSP1045.Prym.TwoStep.rank
#print axioms JSP1045.Prym.TwoStep.griff
