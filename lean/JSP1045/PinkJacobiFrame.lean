import JSP1045.PinkJacobiTensor
import OAI.AlgebraicGeometry.ZilberPink.AG.CPChart

/-! Local holomorphic frames comparable to the chosen representative. -/
noncomputable section
namespace JSP1045.Jacobi
open OAI.NumberTheory.Transcendence Analytic Filter Topology Set Metric
open OAI.AlgebraicGeometry.ZilberPink AG
open _root_.AlgebraicGeometry.PSpace

variable {X I J : Type} [TopologicalSpace X] [Plots X] [Finite I] [Finite J]

def Frames (u : X → I → ℂ) : Prop :=
  ∀ x, ∃ (r : X → I → ℂ) (B : ℝ), 0 ≤ B ∧ HolAt r x ∧
    ∀ᶠ y in 𝓝 x, ∃ s t : ℂ, ‖s‖ ≤ B ∧ ‖t‖ ≤ B ∧ u y = s • r y ∧ r y = t • u y

lemma Frames.reindex {u : X → I → ℂ} (h : Frames u) (j : J → I) :
    Frames (fun x k => u x (j k)) := by
  intro x
  obtain ⟨r,B,b,hr,e⟩ := h x
  refine ⟨fun y k => r y (j k),B,b,regAt_pi.mpr fun k => hr.apply _,?_⟩
  filter_upwards [e] with y hy
  obtain ⟨s,t,a,c,d,g⟩ := hy
  exact ⟨s,t,a,c,funext fun k => congrFun d (j k),funext fun k => congrFun g (j k)⟩

lemma Frames.product {L : Type} [Fintype L] {K : L → Type} [∀ i, Finite (K i)]
    {v : ∀ i, X → K i → ℂ} (h : ∀ i, Frames (v i)) : Frames (tensor v) := by
  classical
  intro x
  choose r B b hr e using fun i => h i x
  refine ⟨tensor r,∏ i, B i,Finset.prod_nonneg (fun i _ => b i),regAt_pi.mpr (fun j => ?_),?_⟩
  · suffices ∀ s : Finset L, HolAt (fun y => ∏ i ∈ s, r i y (j i)) x from this _
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using (show HolAt (fun _ : X => (1:ℂ)) x from regAt_const)
    | @insert i s hi ih => simp_rw [Finset.prod_insert hi]; exact ((hr i).apply _).mul ih
  · filter_upwards [eventually_all.mpr e] with y hy
    choose s t a c d g using hy
    refine ⟨∏ i, s i,∏ i, t i,?_,?_,tensor_smul d,tensor_smul g⟩
    · rw [norm_prod]; exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => a i)
    · rw [norm_prod]; exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => c i)

theorem frames_of_norm [Fintype I] {u : X → I → ℂ} {f : X → CP I}
    (hf : ∀ x, HolAt f x) (rep : ∀ x, Rep (f x) (u x))
    (c : Continuous (fun x => ‖u x‖)) : Frames u := by
  intro x
  obtain ⟨r,hr,e,q⟩ := CP.exists_regAt_rep (hf x) (rep x)
  have p : 0 < ‖u x‖ := norm_pos_iff.mpr (CP.rep_ne_zero (rep x))
  have s : ‖r x‖ = ‖u x‖ := by rw [e]
  have b : ∀ᶠ y in 𝓝 x, ‖u x‖ / 2 < ‖u y‖ ∧ ‖u y‖ < 2 * ‖u x‖ :=
    c.continuousAt.eventually (Ioo_mem_nhds (by dsimp; linarith) (by dsimp; linarith))
  have a : ∀ᶠ y in 𝓝 x, ‖u x‖ / 2 < ‖r y‖ ∧ ‖r y‖ < 2 * ‖u x‖ :=
    hr.continuousAt.norm.eventually (Ioo_mem_nhds (by dsimp; linarith) (by dsimp; linarith))
  refine ⟨r,4,by norm_num,hr,?_⟩
  filter_upwards [a,b,q] with y ay by' qy
  obtain ⟨l,hl⟩ := qy.exists_unit_smul (rep y)
  obtain ⟨m,hm⟩ := (rep y).exists_unit_smul qy
  have hl' : l.val • r y = u y := hl
  have hm' : m.val • u y = r y := hm
  refine ⟨l.val,m.val,?_,?_,hl'.symm,hm'.symm⟩
  · have t := by'.2
    rw [← hl',norm_smul] at t
    nlinarith [ay.1,norm_nonneg l.val]
  · have t := ay.2
    rw [← hm',norm_smul] at t
    nlinarith [by'.1,norm_nonneg m.val]

end JSP1045.Jacobi
#print axioms JSP1045.Jacobi.frames_of_norm
#print axioms JSP1045.Jacobi.Frames.product
