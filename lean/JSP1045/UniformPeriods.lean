import JSP1045.ChartEstimate
import JSP1045.AffineDetect
import JSP1045.UniformArcs

/-! A one-sided uniform estimate for relative periods over a semialgebraic
path family. Paths only need continuity in the time coordinate. -/
noncomputable section
namespace JSP1045.PanelGrowth

open AlgebraicGeometry CategoryTheory Matrix Module Set Opposite
open OAI.NumberTheory.Transcendence Geo Cell Betti Analytic
open scoped unitInterval

variable {T : Type} [SACoord T] {J : Type} [Fintype J]

theorem uniform_relValue {f : T × I → J → ℝ} (sf : SA univ f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u (X D : Type) [TopologicalSpace X] [Plots X]
        [TopologicalSpace D] [Plots D] (g : C(D,X)) (hg : ∀ x, SmoothAt g x)
        {x y : D} (p : Path (g x) (g y)) (coord : X → J → ℝ), Continuous coord →
        (∀ t, coord (p t) = f (u,t)) →
        ∀ (α : Form X) (β : Form D) (v : relCohom ℂ g 1),
          Form.d α = 0 → Form.pullGlobal g hg α = Form.d β →
          (relRestrictSmooth ℂ g hg).H 1 v = Form.relIntegralClass g hg 1 α β →
          ∀ K : ℝ, (∀ t j, |f (u,t) j| ≤ K) →
          ‖β.value x‖ ≤ K → ‖β.value y‖ ≤ K → (∀ t, ChartBound coord α K (p t)) →
          ‖relValue g p v‖ ≤ C * K^2 + 2*K := by
  obtain ⟨C,hC,h⟩ := uniform_pathEval sf
  refine ⟨C,hC,?_⟩
  intro u X D _ _ _ _ g hg x y p coord cc he α β v hc hp hv K hk hx hy ha
  obtain ⟨c,hc,rfl,e₁,e₂⟩ := exists_relIntegral_rep hc hp hv
  change (restrictSmooth ℂ D).f 0 (relCorrection g c) = Form.integralCochain 0 β at e₂
  rw [relValue_cl p hc,evalZero_of_integral e₂,evalZero_of_integral e₂]
  have h0 := (rel_cycle_one_iff.mp hc).1
  have h1 := h u X p coord cc he _ h0 _ _ hk ((norm_nonneg _).trans hx)
    (local_chart_bound h0 e₁ ha)
  exact (norm_sub_le ..).trans (le_trans
    (add_le_add ((norm_add_le ..).trans (add_le_add h1 hx)) hy) (le_of_eq (by ring)))

local notation "Ω" K:arg => NΓ K

theorem uniform_periods [Geo.Comparison] {f : T × I → J → ℝ} (sf : SA univ f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u (k : Type) [Field k] (X D : SchFT k) [Smooth X.π] [Smooth D.π]
      (g : D ⟶ X) (s : k →+* ℂ) {x y : D.pt (Sp.pt s)}
      (p : Path (g.an (Sp.pt s) x) (g.an (Sp.pt s) y))
      (coord : X.pt (Sp.pt s) → J → ℝ), Continuous coord → (∀ t, coord (p t) = f (u,t)) →
      ∀ (a : ((Ω k).obj (op X)).E 1) (b : ((Ω k).obj (op D)).E (1-1)), PairFormCycle g a b →
      ∀ K : ℝ, (∀ t j, |f (u,t) j| ≤ K) →
        ‖(asForm s b).value x‖ ≤ K → ‖(asForm s b).value y‖ ≤ K →
        (∀ t, ChartBound coord (asForm s a) K (p t)) →
        ‖pathTest g s p ((pair g).period s 1 (pairForm g 1 a b))‖ ≤ C * K^2 + 2*K := by
  obtain ⟨C,hC,h⟩ := uniform_relValue sf
  refine ⟨C,hC,?_⟩
  intro u k _ X D _ _ g s x y p coord cc he a b cycle
  exact h u _ _ (g.an (Sp.pt s)) (smoothAtAn _ g) p coord cc he _ _ _
    (asForm_closed s cycle.1) (cycle.pull_asForm s)
    (relRestrictSmooth_period_pairForm s cycle)

end JSP1045.PanelGrowth
#print axioms JSP1045.PanelGrowth.uniform_periods
