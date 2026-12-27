import JSP1045.PrymDivAnalytic
import OAI.NumberTheory.Transcendence.Geo.Point.LocalFamily

/-! General pencils on an arbitrary complex fiber. The affine time
of a branch point on the complement of the poles is minus the ratio. -/
noncomputable section
set_option maxHeartbeats 100000
namespace JSP1045.Prym.BranchSystem
open AlgebraicGeometry CategoryTheory Scheme Set Filter
open OAI.NumberTheory.Transcendence Analytic
open DoubleCover

variable {R : Type} [CommRing R] {X : SchFT R} {Y : SchFT ℂ}
    {L : X.X.Line} {s h : X.X.Raw} (W : BranchSystem L s h X.π)
    {σ : R →+* ℂ} (b : SFT.Cart (Sp.map σ) Y X)

abbrev fiber (q : (Sp R).pt ℂ) := W.pull (X.cart (Sp.map q.toRingHom)).pb

lemma fiber_pencil (u v : W.ι → ℂ) :
    (W.fiber (Sp.pt σ)).Pencil u v ↔ (W.pull (X.cart (Sp.map σ)).pb).Pencil u v := by
  let P := fun τ : R →+* ℂ => (W.pull (X.cart (Sp.map τ)).pb).Pencil u v
  exact iff_of_eq (congrArg P (Sp.toRingHom_pt σ))

theorem general_fiber [Smooth X.π] [IsProper X.π] (hd : ∀ x, X.π.rdim x = 1)
    (q : (Sp R).pt ℂ) [Nonempty (X.π.An q)] :
    ∀ᶠ v in generalCoefficients W.ι ℂ, ∀ᶠ u in generalCoefficients W.ι ℂ,
      (W.fiber q).Pencil u v ∧ v ≠ 0 ∧
      {x : X.π.An q | coef W.w X.π q v x = 0}.Finite ∧
      (∀ x, coef W.w X.π q v x = 0 → coef W.w X.π q u x ≠ 0) ∧
      ∀ x : X.π.An q, 0 < cdim x := by
  obtain ⟨σ,rfl⟩ : ∃ σ, Sp.pt σ = q := ⟨_,Sp.pt_toRingHom q⟩
  let b := X.cart (Sp.map σ)
  let Y : SchFT ℂ := X.baseChange (Sp.map σ)
  have : Smooth Y.π := MorphismProperty.of_isPullback b.pb inferInstance
  have : IsProper Y.π := MorphismProperty.of_isPullback b.pb inferInstance
  obtain ⟨x⟩ := ‹Nonempty (X.π.An (Sp.pt σ))›
  have : Nonempty Y.X := ⟨((points b).symm x).val.support⟩
  have dim (y) := (Hom.rdim_baseChange b.pb y).trans (hd _)
  exact ((W.pull b.pb).general_pencil dim two_ne_zero).mono fun _ hv =>
    hv.mono fun _ p => ⟨(W.fiber_pencil _ _).mpr p,W.realize b hd p⟩

abbrev view (v : W.ι → ℂ) (x : ((W.pull b.pb).away v).ratPt) :=
  points b (((W.pull b.pb).inc v).pt x)

lemma view_injective (v : W.ι → ℂ) : Function.Injective (W.view b v) :=
  (points b).injective.comp (SFT.Hom.injective_pt _)

lemma range_view (v : W.ι → ℂ) (x : X.π.An (Sp.pt σ)) :
    x ∈ range (W.view b v) ↔ coef W.w X.π (Sp.pt σ) v x ≠ 0 := by
  obtain ⟨q,rfl⟩ := (points b).surjective x
  have e : points b q ∈ range (W.view b v) ↔ q ∈ range ((W.pull b.pb).inc v).pt :=
    ⟨fun ⟨y,hy⟩ => ⟨y,(points b).injective hy⟩,fun ⟨y,hy⟩ => ⟨y,congrArg (points b) hy⟩⟩
  rw [e,SFT.mem_range_openImm _ q,((W.pull b.pb).reg v).mem_unitOpen,
    ← W.eval_section,ne_eq,pt.eval_eq_zero_iff]
  exact not_not.symm

lemma eval_time (u v : W.ι → ℂ) (x : ((W.pull b.pb).away v).ratPt) :
    x.val.eval (-(W.pull b.pb).ratio u v) =
      -coef W.w X.π (Sp.pt σ) u (W.view b v x) / coef W.w X.π (Sp.pt σ) v (W.view b v x) := by
  rw [view,← W.eval_section,← W.eval_section]
  unfold ratio
  rw [map_neg,map_mul,neg_div,div_eq_mul_inv]
  simp only [SFT.Hom.pt,pt.eval_pt]
  congr 2
  exact (Units.map x.val.eval.toMonoidHom ((W.pull b.pb).denom v)).val_inv_eq_inv_val

end JSP1045.Prym.BranchSystem
#print axioms JSP1045.Prym.BranchSystem.general_fiber
#print axioms JSP1045.Prym.BranchSystem.eval_time
