import JSP1045.PrymDivRoute
import JSP1045.PrymVanFull

/-! Full matrix span for the anti-invariant cohomology, over a prescribed
Legendre loop, on any interior admitting a linked pencil. -/
noncomputable section
set_option maxHeartbeats 580000
namespace JSP1045.Prym.InteriorCover
open AlgebraicGeometry CategoryTheory Scheme Set Filter
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems MumfordTate.M
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients FlagGeneration.CurveDetection

variable {K J : Hall} {X : SchFT K.A} {L : X.X.Line} {s h : X.X.Raw}
    {W : BranchSystem L s h X.π} {u : Pass J K} {C : FreeBase (hallChart J) W.ι}
    (P : InteriorCover W u C) {Y : SchFT ℂ} {σ : K.A →+* ℂ}
    (b : SFT.Cart (Sp.map σ) Y X) (D : W.system)

    {x : C.star.U.Pt} (hx : x.toRingHom.comp P.baseRing = σ)

open Curves Vanishing Betti Analytic Matrix

include hx D in
theorem matrix_span [Connectivity] [Smooth X.π] [IsProper X.π]
    [IsLocallyNoetherian X.X] [StiffGeometry]
    (u₁ v₁ : W.ι → ℂ) {i : W.ι} (hi : v₁ i ≠ 0)
    (hd : ∀ x, X.π.rdim x = 1) (p : (W.pull b.pb).Linked u₁ v₁)
    (l : Pass C.star.U.H (LegendreFamily.line J.E).H)
    (hl : l.ψ ((LegendreFamily.line J.E).X ()) = C.time)
    {n : Type} [DecidableEq n] [Fintype n]
    (d : (n → ℚ) ≃ₗ[ℚ] P.anti x) (A : Path x x → Matrix n n ℚ)
    (rep : ∀ q y, P.stiff.tr ℚ 1 (.mk q) (d y).val = (d (A q *ᵥ y)).val)
    (t : Path (l.pt x) (l.pt x)) :
    Submodule.span ℂ {M | ∃ q : Path x x, FixedBase C.origin q ∧
      (q.map l.pt.continuous).Homotopic t ∧ (A q).map (algebraMap ℚ ℂ) = M} = ⊤ := by
  let f := DoubleCover.split i u₁ v₁ hi
  let a := P.atParam b D f hx
  obtain ⟨j,hj⟩ := P.respond b D f hx l hl
  choose q hq hq' he using hj t
  let e := j.trans d.symm
  have h (y) : d (e y) = j y := d.apply_symm_apply _
  have r (k : πpath a a) (y) : A (q k) *ᵥ e y = e (action k y) := by
    apply d.injective
    apply Subtype.ext
    rw [← rep,h,h]
    exact he k y
  have span := W.span b D u₁ v₁ hi hd p a e (fun k => A (q k)) r
  refine top_unique (span.ge.trans (Submodule.span_mono ?_))
  rintro _ ⟨k,rfl⟩
  exact ⟨q k,hq k,hq' k,rfl⟩

end JSP1045.Prym.InteriorCover
#print axioms JSP1045.Prym.InteriorCover.matrix_span
