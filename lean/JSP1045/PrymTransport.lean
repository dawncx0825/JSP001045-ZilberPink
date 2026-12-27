module

public import JSP1045.PrymModerate
public import JSP1045.PrymDense
import all OAI.AlgebraicGeometry.ZilberPink.Jacobi.PeriodGeneration.PeriodSystem

/-! Verification of the two growth hypotheses of Prepared from the
growth of the ambient smoothing panel and the actual algebraic maps. -/

@[expose] public section
noncomputable section
namespace JSP1045.Prym
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems Matrix Filter
open OAI.AlgebraicGeometry.ZilberPink Period Jacobi.PeriodGeneration Coefficients
open scoped Matrix.Norms.Elementwise
variable {H : Hall} {m n k i j : FI} {Y : Panel 2 H m}
    {Q : Panel 2 H n} {V : Panel 2 H k}

theorem moderate_pan (e : TensorExpr) (h : Moderate Y.P) : Moderate (pan Y e).P := by
  intro S _ _ _ x cont sa g gr
  obtain ⟨pos,neg⟩ := h x cont sa g gr
  obtain ⟨a,p,q⟩ := ((large pos).and (large neg)).exists
  have both (t) : biSize ((pan Y e).P (x t)) ≤ g.base t ^ (a * cost e) := by
    rw [pan_P,pow_mul]
    exact biSize_eval_le (one_le_pow₀ (g.one _)) (max_le (p t) (q t)) e
  constructor
  · exact fun b c => ⟨_,fun t => (norm_entry_le_entrywise_sup_norm _).trans
      ((norm_le_biSize _).trans (both t))⟩
  · exact fun b c => ⟨_,fun t => (norm_entry_le_entrywise_sup_norm _).trans
      ((norm_inv_le_biSize _).trans (both t))⟩

theorem prepared_of_box (b : Box i V) (g : b.X.Good) (h : Moderate V.P) : Prepared V :=
  ⟨g.sound,h,g.four,⟨b.weight,g.W⟩,⟨b.grade,g.F⟩⟩

theorem extract_of_maps (fr : Framed Y)
    (b : Box i Q) (g : b.X.Good) (c : Box j V) (z : c.X.Good)
    (e : TensorExpr) (f : Q.Map (pan Y e)) (h : Q.Map V) (inj : f.Mono) (sur : h.Epi)
    (t : TensorExpr) (u : (Panel.tate _ _ 1).Map (pan Y t)) (mono : u.Mono) :
    Extract Y V := by
  have q : Moderate Q.P := moderate_sub f inj (moderate_pan (Y := Y) e fr.moderate)
  exact ⟨prepared_of_box c z (moderate_quot h sur q),
    ⟨n,Q,prepared_of_box b g q,e,f,h,inj,sur⟩,⟨t,u,mono⟩⟩

end JSP1045.Prym
#print axioms JSP1045.Prym.extract_of_maps
