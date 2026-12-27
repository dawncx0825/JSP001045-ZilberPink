import JSP1045.PrymPanel
import JSP1045.MarkLocalFrame

/-!
# Integral panels for the first cohomology of a smooth projective family
We use purity of its fibers to give a fixed weight filtration. The
projectors come from the logarithmic model and the first-degree bound.
-/
noncomputable section
namespace JSP1045.Prym

open OAI.NumberTheory.Transcendence
open AlgebraicGeometry CategoryTheory Module Cell Geo Function Groups Matrix
open PeriodBounds.GeometricFamilies PeriodBounds.MarkedSystems MumfordTate
open JSP1045.BettiFrame JSP1045.BettiFrame.Family

variable [Mixed] {H : Hall} {n : Type} [Fintype n] [DecidableEq n]
  (D : SchFT H.A) [Smooth D.π] [IsProjective D.π]

private theorem pure_weight {s : H.Mark}
    {b : Basis n ℚ ((single D).HB (H.seat (H.loc s)) ℚ 1)} {M : MHS n}
    (h : FitsMHS _ b M) (w : ℤ) :
    M.W w = if 1 ≤ w then ⊤ else ⊥ := by
  let a := Sp.map (H.eval s)
  let e := hol_pt_comp (RingHom.id_comp (H.eval s))
  have : IsProjective (D.baseChange a).π :=
    IsProjective.of_isPullback (D.cart a).pb inferInstance
  have : Smooth (D.baseChange a).π :=
    MorphismProperty.of_isPullback (D.cart a).pb (inferInstanceAs (Smooth D.π))
  let p := Along.singleCart (D.cart a)
  have hp := Along.isCart_singleCart (D.cart a)
  rw [(h (.id ℂ) p e hp).1 w]
  split
  · rw [projective_W_top _ _ _ ‹1 ≤ w›, Submodule.comap_top]
  · rw [projective_W_bot _ _ _ (lt_of_not_ge ‹¬1 ≤ w›), Submodule.comap_bot]
    exact LinearMap.ker_eq_bot.mpr
      ((hp.bijective_pullB ℂ 1 e).injective.comp (betti_bijective b).injective)

variable [FrameMixed] [BettiMarkingLaws] [LogFam.EvalFacts]

theorem compact_panel
    (m : Marking H n (single D) 1)
    (d : Basis n H.A ((single D).HN 1)) :
    ∃ Q : Panel 2 H n, m.DefinesPeriodFrame d Q ∧ ((∃ ω, Q.Fits ω) → Q.Sound) := by
  have h : Compatible (single D) := Compatible.single (SnPair.compact D)
  obtain ⟨A,hA,-⟩ := BettiMarkingLaws.rod 2 (BettiMarkingLaws.solid h) m
  choose M hM using fun s => fits_basis (H.loc s).toRingHom (m.b s)
  let R : HodgeSystem 2 H n :=
    ⟨A,M,fun s t => funext fun w =>
      (pure_weight D (hM s) w).trans (pure_weight D (hM t) w).symm,
      fun s t e => fits_shift e (hM s) (hM t) ⟨hA.shift s t e⟩⟩
  have hR : m.DefinesRail R := ⟨hA,hM⟩
  choose Y hY using fun s =>
    (period_exists (LogModel.period_bc_all (H := H) h 1 (H.eval s)) (m.b s) d).exists
  obtain ⟨V,hV,-⟩ := panel_of_periods hR hY
  exact ⟨V,hV,fun fit => first_sound hV.toDefinesRail (fun _ => le_rfl)
    fit (LogModel.panel_projector h hV 1)⟩

end JSP1045.Prym
#print axioms JSP1045.Prym.compact_panel
