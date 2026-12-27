import JSP1045.PrymDivPencil
import JSP1045.PrymVanFamily
import OAI.NumberTheory.Transcendence.Geo.An.Smooth
import OAI.NumberTheory.Transcendence.Geo.Point.Yoneda

/-! Geometric pencils on the complex fiber give the hypotheses on
the analytic coefficient functions used in the vanishing-cycle argument. -/
noncomputable section
set_option maxHeartbeats 80000
namespace JSP1045.Prym.BranchSystem
open AlgebraicGeometry CategoryTheory Scheme Set Filter
open OAI.NumberTheory.Transcendence Analytic
open DoubleCover

variable {R : Type} [CommRing R] {X : SchFT R} {Y : SchFT ℂ}
    {L : X.X.Line} {s h : X.X.Raw} (W : BranchSystem L s h X.π)
    {σ : R →+* ℂ} (b : SFT.Cart (Sp.map σ) Y X)

def points (b : SFT.Cart (Sp.map σ) Y X) : Y.ratPt ≃ X.π.An (Sp.pt σ) :=
  b.ptEquiv' (s := Sp.pt (RingHom.id ℂ)) (by simp)

lemma eval_section (u : W.ι → ℂ) (x : Y.ratPt) :
    x.val.eval ((W.pull b.pb).sectionAt u) = coef W.w X.π (Sp.pt σ) u (points b x) := by
  change x.val.eval (Y.π.linCombo u (fun i => b.hom.rawMap (W.w i))) =
    ∑ i, u i * (b.hom.pt x.val).eval (W.w i)
  simp only [Hom.linCombo,map_sum,map_mul,Hom.eval_spCoord,x.property,Sp.toRingHom_pt,
    RingHom.id_apply,pt.eval_pt]

lemma poles [IsProper Y.π] (hd : ∀ x, Y.π.rdim x = 1)
    {v : W.ι → ℂ} (hv : ∃ I, SimpleSection Y ((b.hom.lineMap L)^2)
      ((W.pull b.pb).sectionAt v) I) :
    {x : X.π.An (Sp.pt σ) | coef W.w X.π (Sp.pt σ) v x = 0}.Finite := by
  obtain ⟨I,g⟩ := hv
  have hf := (support_finite (X := Y) g.transv hd ()).preimage Y.support_injective.injOn
  apply (hf.image (points b)).subset
  intro x hx
  obtain ⟨q,rfl⟩ := (points b).surjective x
  refine ⟨q,?_,rfl⟩
  change coef W.w X.π (Sp.pt σ) v (points b q) = 0 at hx
  rw [← W.eval_section,pt.eval_eq_zero_iff] at hx
  exact not_not.mp (mt (g.unit _).mpr hx)

lemma realize [Smooth X.π] [IsProper Y.π] (hd : ∀ x, X.π.rdim x = 1)
    {u v : W.ι → ℂ} (p : (W.pull b.pb).Pencil u v) :
    v ≠ 0 ∧ {x : X.π.An (Sp.pt σ) | coef W.w X.π (Sp.pt σ) v x = 0}.Finite ∧
      (∀ x, coef W.w X.π (Sp.pt σ) v x = 0 → coef W.w X.π (Sp.pt σ) u x ≠ 0) ∧
      ∀ x : X.π.An (Sp.pt σ), 0 < cdim x := by
  have dim (y) := (Hom.rdim_baseChange b.pb y).trans (hd _)
  refine ⟨p.direction,W.poles b dim p.pole,?_,?_⟩
  · intro x
    obtain ⟨q,rfl⟩ := (points b).surjective x
    rw [← W.eval_section,← W.eval_section,pt.eval_eq_zero_iff,ne_eq,pt.eval_eq_zero_iff]
    exact fun hv hu => hu (p.disjoint _ hv)
  · intro x
    rw [Hom.cdim_an,hd]
    exact zero_lt_one

end JSP1045.Prym.BranchSystem
#print axioms JSP1045.Prym.BranchSystem.realize
