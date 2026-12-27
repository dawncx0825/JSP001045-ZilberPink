import JSP1045.PrymWeightTransport
import JSP1045.PrymArcLocal

/-! Local constancy of the projected weight filtration. -/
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
    {n m : Type} [DecidableEq n] [Fintype n] [Fintype m] [DecidableEq m] {V : Coeff (H b) n}
    {A : J.Mark → Matrix m n ℂ} (R : ∀ s, ImageAt b (o.pt (J.loc s)) V (A s))
    (eq : ∀ s t e, V.P t = GeneralLinearGroup.map η (V.shift s t e) * V.P s)
    (c : Continuous A)

include r eq c z in
theorem weight_constant (s t : J.Mark) : (R s).weight = (R t).weight := by
  suffices h : IsLocallyConstant (fun i => (R i).weight) from
    h.apply_eq_of_preconnectedSpace s t
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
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
  let v (i : I) := L.column ha z (w i) (e i)
  let u (i : I) := basicArc r (x := J.loc (p i)) (v i)
  have h := L.moving_family z w
  have q := L.moving_tip ha w
  have k := same_along r p.toContinuousMap v h q V
  have cmp := rows_equal eq u (L.across ha z r w e) (fun i => R (p i)) (c.comp p.continuous) k 0 1
  have l := (R (p 0)).weight_eq (R (p 1)) eq (u 0) (u 1) (k 0 1) cmp
  rw [p.source,p.target] at l
  exact l.symm

end JSP1045.Prym.Bank
#print axioms JSP1045.Prym.Bank.weight_constant
