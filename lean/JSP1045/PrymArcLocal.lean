import JSP1045.PrymArcMotion
import JSP1045.PrymArcSlide
import JSP1045.PrymArcAnchor

/-! Local path compatibility in any induction chart. Work in a disk
centered over the first mark. Only the initial line uses the radial
existence theorem. Its phase is then kept for the whole path. -/
noncomputable section
set_option maxHeartbeats 430000
namespace JSP1045.Prym.Bank
open Matrix OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent FlagGeneration.CurveDetection
open Lattice.Chart Disk Disk.Coordinates Filter _root_.Topology Set Metric
open scoped unitInterval
local notation "η" => algebraMap ℚ ℂ
local notation "ρ" => algebraMap ℚ ℚ_[2]
variable [Current] {S J : Hall} {b : CurveInduction S} {o : Hom J b.Y.H}
    (z : o.ψ b.t = 0) {g : Pass J S} (r : b.x.comp o = g.toHom)
    {n m : Type} [DecidableEq n] [Fintype n] [Fintype m] {V : Coeff (H b) n}
    {A : J.Mark → Matrix m n ℂ} (R : ∀ s, ImageAt b (o.pt (J.loc s)) V (A s))
    (eq : ∀ s t e, V.P t = GeneralLinearGroup.map η (V.shift s t e) * V.P s)
    (c : Continuous A)

include r eq c in
theorem follows : FollowsLocally R z := by
  let := Fintype.ofFinite b.ι
  let y := o.pt ∘ J.loc
  have cy : Continuous y := o.pt.continuous.comp J.loc.continuous
  have hy (s : J.Mark) : y s b.t = 0 := by change J.loc s (o.ψ b.t) = 0;rw [z,map_zero]
  intro s
  obtain ⟨D⟩ := coordinates b (hy s) (show y s 1 ≠ 0 by simp)
  obtain ⟨a,ha⟩ := D.lift
  obtain ⟨d⟩ := basic_exists o z (J.loc s)
  obtain ⟨_,_,L,-,-⟩ := (basicArc r d).line_cut D
  let O := {t | other b (y t) ∈ D.W ∧ D.F (other b (y t),0) = y t}
  have nb : O ∈ 𝓝 s := by
    have m := ((continuous_other b).comp cy).tendsto s
    filter_upwards [m (ball_mem_nhds _ D.pos),(cy.tendsto s).eventually D.left] with t ht et
    rw [hy] at et
    exact ⟨ht,et⟩
  filter_upwards [pathComponentIn_mem_nhds nb] with t ht
  obtain ⟨p,hp⟩ := (show JoinedIn O s t from ht)
  let w : C(I,D.W) := ⟨fun i => ⟨other b (y (p i)),(hp i).1⟩,
    ((continuous_other b).comp (cy.comp p.continuous)).subtype_mk _⟩
  have e (i : I) : D.point (w i) 0 = o.pt (J.loc (p i)) := (hp i).2
  have l : Neighbors R z (p 0) (p 1) :=
    motion r p.toContinuousMap (fun i => L.column ha z (w i) (e i))
      (L.moving_family z w) (L.moving_tip ha w) R eq c (L.across ha z r w e)
  rw [p.source,p.target] at l
  exact l

include r eq c in
theorem of_anchor [DecidableEq m] (Y : ArithmeticSystem 2 J m)
    (u : Arc b o z (J.loc J.zero))
    (anc : ∀ q : J.Anchor, (Y.tr _ _ q).val * ((R J.zero).row u).map ρ =
      ((R J.zero).row u).map ρ * (V.tr _ _ (u.up u q)).val)
    (s t : J.Mark) (v : Arc b o z (J.loc s)) (w : Arc b o z (J.loc t))
    (p : J.Route (J.loc s) (J.loc t)) :
    (Y.tr s t p).val * ((R s).row v).map ρ =
      ((R t).row w).map ρ * (V.tr _ _ (v.up w p)).val :=
  arithmetic R u Y eq (fun i => basicArc r (Classical.choice (basic_exists o z (J.loc i))))
    (follows z r R eq c) anc s t v w p

end JSP1045.Prym.Bank
#print axioms JSP1045.Prym.Bank.of_anchor
