import JSP1045.PrymArcLocal
import JSP1045.PrymArcContinuous
import JSP1045.PrymArcRope

/-! Lift a family with fixed time-coordinate and compare the rows at
its two ends. No special arithmetic hypothesis along the path. -/
noncomputable section
set_option maxHeartbeats 360000
namespace JSP1045.Prym.Bank
open Matrix OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent FlagGeneration.CurveDetection
open Lattice.Chart Filter _root_.Topology Set
open scoped unitInterval
local notation "η" => algebraMap ℚ ℂ
variable [Current] {S J : Hall} {b : CurveInduction S} {o : Hom J b.Y.H}
    {z : o.ψ b.t = 0} {g : Pass J S} (r : b.x.comp o = g.toHom)
    {n m : Type} [DecidableEq n] [Fintype n] [Fintype m] {V : Coeff (H b) n}
    (p : C(I,J.Mark)) (v : ∀ i, MarkedRay (H b) (basicEdge b o z) (J.loc (p i)).toRingHom)
    (h : (basicEdge b o z).Family (fun i => (v i).ray))
    (q : Continuous (fun i => (v i).lift 1))

variable (u : Arc b o z (J.loc J.zero))

include h q in
theorem rope_along (V : Coeff (H b) n) (s t : I) :
    V.tr _ _ (u.up (basicArc r (x := J.loc (p s)) (v s)) (J.rope (p s))) =
      V.tr _ _ (u.up (basicArc r (x := J.loc (p t)) (v t)) (J.rope (p t))) := by
  let d : Path s t := ⟨⟨Set.Icc.convexComb s t,Set.Icc.continuous_convexComb _ _⟩,by simp,by simp⟩
  let k : Path (p (d 0)) (p (d 1)) := ⟨⟨_,p.continuous.comp d.continuous⟩,rfl,rfl⟩
  let a (i) := basicArc r (x := J.loc (p i)) (v i)
  have e : V.tr _ _ ((a (d 0)).up (a (d 1)) (J.sail ((Path.Homotopic.Quotient.mk k).map J.loc))) = 1 := by
    unfold a
    erw [basic_up]
    exact family_transport V.toArithmeticSystem k _ (q.comp d.continuous) _ (h.comp d.continuous)
      (fun i => (v (d i)).runs) rfl rfl (v (d 0)).runs (v (d 1)).runs
  have f := u.tr_trans (a (d 0)) V.toArithmeticSystem (a (d 1)) (J.rope (p (d 0)))
    (J.sail ((Path.Homotopic.Quotient.mk k).map J.loc))
  rw [J.rope_sail,e,one_mul,d.source,d.target] at f
  exact f.symm

open Disk Disk.Coordinates Metric
include r in
theorem patches (V : Coeff (H b) n) (s : J.Mark) :
    ∃ O ∈ 𝓝 s, ∀ p : C(I,J.Mark), (∀ i, p i ∈ O) →
      ∃ v : ∀ i, Arc b o z (J.loc (p i)), Across v ∧
        (∀ i j, V.tr _ _ (v i).inertia = V.tr _ _ (v j).inertia) ∧
        ∀ i j, V.tr _ _ (u.up (v i) (J.rope (p i))) = V.tr _ _ (u.up (v j) (J.rope (p j))) := by
  let := Fintype.ofFinite b.ι
  let y := o.pt ∘ J.loc
  have cy : Continuous y := o.pt.continuous.comp J.loc.continuous
  have hy (s : J.Mark) : y s b.t = 0 := by change J.loc s (o.ψ b.t) = 0;rw [z,map_zero]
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
  refine ⟨O,nb,fun p hp => ?_⟩
  let w : C(I,D.W) := ⟨fun i => ⟨other b (y (p i)),(hp i).1⟩,
    ((continuous_other b).comp (cy.comp p.continuous)).subtype_mk _⟩
  have e (i : I) : D.point (w i) 0 = o.pt (J.loc (p i)) := (hp i).2
  let v (i : I) := L.column ha z (w i) (e i)
  refine ⟨fun i => basicArc r (v i),L.across ha z r w e,?_,?_⟩
  · exact same_along r p v (L.moving_family z w) (L.moving_tip ha w) V
  exact rope_along r p v (L.moving_family z w) (L.moving_tip ha w) u V

end JSP1045.Prym.Bank
#print axioms JSP1045.Prym.Bank.patches
