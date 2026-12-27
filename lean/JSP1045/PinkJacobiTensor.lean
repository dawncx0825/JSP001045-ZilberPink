import JSP1045.PinkJacobiCore

noncomputable section
namespace JSP1045.Jacobi
open Filter Topology
variable {X I J : Type} [TopologicalSpace X] {D : Reduction X}

lemma Travel.reindex {u : X → I → ℂ} {w : X → ℝ} {p : ℂ → X} {B : ℝ}
    (h : Travel u w p B) (j : J → I) : Travel (fun x k => u x (j k)) w p B := by
  obtain ⟨a,s,t,e⟩ := h.lift
  exact ⟨h.pos,a,s,fun k => t _,e⟩

lemma ControlData.reindex {u : X → I → ℂ} {w : X → ℝ} (h : ControlData D u w)
    (j : J → I) : ControlData D (fun x k => u x (j k)) w := by
  refine ⟨h.pos,fun x hx hn => ?_,?_,fun x => ?_⟩
  · obtain ⟨s,b,e⟩ := h.bottom x hx hn
    exact ⟨s,b,funext fun k => congrFun e (j k)⟩
  · obtain ⟨B,b,e⟩ := h.horiz
    exact ⟨B,b,fun x hx hn => (e x hx hn).reindex j⟩
  · obtain ⟨B,b,e⟩ := h.vert x
    exact ⟨B,b,e.mono fun _ r => r.reindex j⟩

variable [Fintype I] {K : I → Type} {v : ∀ i, X → K i → ℂ} {w : I → X → ℝ}
def tensor (v : ∀ i, X → K i → ℂ) (x : X) (j : ∀ i, K i) := ∏ i, v i x (j i)

lemma weighted_tensor (v : ∀ i, X → K i → ℂ) (w : I → X → ℝ) :
    weighted (tensor v) (fun x => ∏ i, w i x) = tensor (fun i => weighted (v i) (w i)) := by
  funext x j
  simp only [weighted,tensor,Pi.smul_apply,smul_eq_mul,Complex.ofReal_prod,Finset.prod_mul_distrib]

lemma tensor_smul {a b : ∀ i, K i → ℂ} {s : I → ℂ} (h : ∀ i, a i = s i • b i) :
    (fun j : ∀ i, K i => ∏ i, a i (j i)) =
      (∏ i, s i) • (fun j : ∀ i, K i => ∏ i, b i (j i)) := by
  funext j
  simp only [h,Pi.smul_apply,smul_eq_mul,Finset.prod_mul_distrib]

theorem ControlData.product (h : ∀ i, ControlData D (v i) (w i)) :
    ControlData D (tensor v) (fun x => ∏ i, w i x) := by
  have nn (i) (x) := ((h i).pos x).le
  refine ⟨fun x => Finset.prod_pos fun i _ => (h i).pos x,fun x hx hn => ?_,?_,fun x => ?_⟩
  · choose s b e using fun i => (h i).bottom x hx hn
    refine ⟨∏ i, s i,?_,?_⟩
    · rw [norm_prod]
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => b i)
    · rw [weighted_tensor]
      exact tensor_smul e
  · choose B b e using fun i => (h i).horiz
    exact ⟨∏ i, B i,Finset.one_le_prod₀ (fun i _ => b i),
      fun x hx hn => Travel.prod (fun i => e i x hx hn) nn⟩
  · choose B b e using fun i => (h i).vert x
    exact ⟨∏ i, B i,Finset.one_le_prod₀ (fun i _ => b i),
      (eventually_all.mpr e).mono fun _ r => Travel.prod r nn⟩

end JSP1045.Jacobi
#print axioms JSP1045.Jacobi.ControlData.product
