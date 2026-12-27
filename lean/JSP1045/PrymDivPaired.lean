import JSP1045.PrymDivLoops
import JSP1045.PrymClock
import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Variety

/-! Independent vertical loops in the branch and Legendre parameters.
The interior is allowed to be an arbitrary open chart of the product. -/
noncomputable section
set_option maxHeartbeats 180000
namespace JSP1045.Prym.FreeBase
open AlgebraicGeometry CategoryTheory Set Filter
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink AG Jacobi Coefficients FlagGeneration.CurveDetection

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {S : AffineChart E} {α : Type} [Fintype α] (B : FreeBase S α)
    (c h : α → S.A)

abbrev origin (x : B.star.U.Pt) := B.x.pt (B.star.loc.pt x)
abbrev coeff (x : B.star.U.Pt) := B.star.loc.pt x ∘ B.branch c h

theorem paired_loops {H : Hall} (l : Pass B.star.U.H H) (d : H.A)
    (inj : Function.Injective (fun w : H.Pt => w d)) (hl : l.ψ d = B.time)
    {Ω : Set (α → ℂ)} (ho : ZO Ω)
    {x : B.star.U.Pt} (a : B.coeff c h x ∈ Ω)
    (p : Path (l.pt x) (l.pt x))
    (b : Path (⟨B.coeff c h x,a⟩ : Ω) ⟨B.coeff c h x,a⟩) :
    ∃ (q : Path x x) (r : Path (⟨B.coeff c h x,a⟩ : Ω) ⟨B.coeff c h x,a⟩),
      FixedBase B.origin q ∧ (q.map l.pt.continuous).Homotopic p ∧
      r.Homotopic b ∧ ∀ t, B.coeff c h (q t) = (r t).val := by
  let f (y : B.star.U.Pt) := ((B.origin y, B.star.loc.pt y B.t), B.coeff c h y)
  have hf : OpenImm f := B.exterior c h
  have : Fact (ZLC Ω) := ⟨ho.zlc⟩
  have : Smooth (model (H.Pt × Ω)).π :=
    smooth_prod inferInstance (ho.openImm_val.smooth (smooth_pi fun _ => smooth_complex))
  let g (w : H.Pt × Ω) := ((B.origin x, w.1 d), w.2.val)
  have hg : Morph g := ((Morph.const _).prodMk ((morph_hall H _).comp morph_fst)).prodMk
    (morph_val.comp morph_snd)
  have eq (z : B.star.U.Pt) : l.pt z d = B.star.loc.pt z B.t := by
    change z (l.ψ d) = _
    rw [show l.ψ d = _ from hl]
    rfl
  have e : g (l.pt x,⟨B.coeff c h x,a⟩) = f x := Prod.ext (Prod.ext rfl (eq x)) rfl
  obtain ⟨q,r,hr,hq⟩ := move_loop hf hg e (p.prod b)
  have el : q.map l.pt.continuous = r.map continuous_fst := by
    apply Path.ext
    funext t
    apply inj
    exact (eq (q t)).trans (Prod.mk.inj (Prod.mk.inj (hq t)).1).2
  refine ⟨q,r.map continuous_snd,fun t => (Prod.mk.inj (Prod.mk.inj (hq t)).1).1,?_,
    hr.map ⟨_,continuous_snd⟩,fun t => (Prod.mk.inj (hq t)).2⟩
  rw [el]
  exact hr.map ⟨_,continuous_fst⟩

end JSP1045.Prym.FreeBase
#print axioms JSP1045.Prym.FreeBase.paired_loops
