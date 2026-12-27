import JSP1045.MarkFamily
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Cohomology.Periods

/-! Degree-one cohomology panels for a smooth open family with marked
sections. The formation of the panel only uses the comparison on the
given family and does not require a functoriality theorem for all cells. -/
noncomputable section
namespace JSP1045.BettiFrame.Family

open OAI.NumberTheory.Transcendence
open AlgebraicGeometry CategoryTheory Cell Groups Matrix Module Geo
open PeriodBounds.GeometricFamilies PeriodBounds.MarkedSystems

variable {H : Hall} {X : Cell (SchFT H.A)} {i : ℤ}
    {n : Type} [Fintype n] [DecidableEq n]

private theorem period_remark [HBFinite] {x y : H.Pt} (e : x = y)
    {b : Basis n ℚ (X.HB (H.seat x) ℚ i)}
    {c : Basis n ℚ (X.HB (H.seat y) ℚ i)}
    {d : n → X.HN i} {U : Matrix n n ℚ} {A B : GL n ℂ}
    (hb : FitsPeriod _ b d A) (hc : FitsPeriod _ c d B)
    (h : Expresses U (fun j => Marking.remark e (b j)) c) :
    B.val = U.map (algebraMap ℚ ℂ) * A.val := by
  subst y
  have z := FitsPeriod.square (s := x.toRingHom) (t := x.toRingHom) hb hc
    (g := id) (f := id) h (Expresses.one d) LinearMap.id (fun _ => rfl) (fun _ => rfl)
  simpa only [Matrix.map_one _ (_root_.map_zero _) (_root_.map_one _), Matrix.mul_one] using z

variable {p : ℕ} [Fact p.Prime]

theorem panel_of_periods [HBFinite] {m : Marking H n X i}
    {R : HodgeSystem p H n} (hR : m.DefinesRail R)
    {d : Basis n H.A (X.HN i)} {Y : H.Mark → GL n ℂ}
    (hY : ∀ s, FitsPeriod _ (m.b s) d (Y s)) :
    ∃ V : Panel p H n, m.DefinesPeriodFrame d V ∧
      V.toHodgeSystem = R ∧ V.P = Y := by
  refine ⟨⟨R,Y,fun s t e => Units.ext ?_⟩,⟨hR,hY⟩,rfl,rfl⟩
  exact period_remark e (hY s) (hY t) ⟨hR.shift s t e⟩

variable [Geo.Mixed] [MumfordTate.FrameMixed] [BettiMarkingLaws]
    {I : Type} [Finite I] (P : SNC H.A) (u : I → (SFT.base (Sp H.A) ⟶ P.U))

theorem marked_panel (m : Marking H n (P.U.markCell u) 1) (hm : m.Lattice)
    (d : Basis n H.A ((P.U.markCell u).HN 1))
    (bc : ∀ s, IsBC (H.eval s) ((P.U.markCell u).periodN (H.eval s) 1))
    (p : ℕ) [Fact p.Prime] :
    ∃ V : Panel p H n, m.DefinesPeriodFrame d V ∧ V.Integral ∧ V.BettiIntegral := by
  obtain ⟨R,hR,hI,hB⟩ := rail_of_marking P u m hm p
  choose Y hY using fun s => (period_exists (bc s) (m.b s) d).exists
  obtain ⟨V,hV,e,-⟩ := panel_of_periods hR hY
  subst R
  exact ⟨V,hV,hI,hB⟩

end JSP1045.BettiFrame.Family
#print axioms JSP1045.BettiFrame.Family.marked_panel

