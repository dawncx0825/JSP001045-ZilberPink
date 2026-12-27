import JSP1045.PrymArithmeticCut
import OAI.AlgebraicGeometry.ZilberPink.Tangent.Diagram

/-! Every edge in the induction criterion carries each marked ray to a
path with its prescribed logarithm, including a unit change of parameter. -/
noncomputable section
set_option maxHeartbeats 270000
namespace JSP1045.Prym
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent FlagGeneration.CurveDetection
open Filter _root_.Topology Set Lattice.Chart Disk.Coordinates
open scoped unitInterval
variable {S D U : Hall} {b : CurveInduction S} {e : Edge D.A U.A}

structure Bank (b : CurveInduction S) (e : Edge D.A U.A) where
  f : Pass U (H b)
  g : Pass D S
  a : b.Y.A →+* e.A
  op : f.ψ.comp b.star.loc.ψ = e.loc.comp a
  face : g.ψ = (e.base.comp a).comp b.x.ψ
  d : e.A
  unit : IsUnit d
  one : e.base d = 1
  coord : e.t = a b.t * d

namespace Bank
variable (r : Bank (D := D) (U := U) b e)

def origin : Hom D b.Y.H where
  ψ := e.base.comp r.a
  le := r.g.le
  comm c := by
    have k : b.x.ψ (algebraMap S.E S.A c) = algebraMap S.E b.Y.A c := b.x.comm c
    have h := r.g.comm c
    rw [r.face,RingHom.comp_apply,k] at h
    exact h

lemma zero (x : D.Pt) : r.origin.pt x b.t = 0 := by
  have q : e.base (r.a b.t) = 0 := by
    simpa only [r.coord,map_mul,r.one,mul_one] using e.zero
  change x (e.base (r.a b.t)) = 0
  rw [q,map_zero]

variable {x : D.Pt} (v : MarkedRay U e x.toRingHom)

lemma point (i : I) (hi : 0 < i) (w : b.Y.A) :
    v.ray.point i (r.a w) = wet b (r.f.lift (v.lift i)) w := by
  have u : r.f.ψ (b.star.loc.ψ w) = e.loc (r.a w) := RingHom.congr_fun r.op _
  rw [v.loc _ hi,RingHom.comp_apply]
  change _ = (H b).eval (r.f.lift (v.lift i)) (b.star.loc.ψ w)
  rw [r.f.eval_lift,RingHom.comp_apply,u]

lemma ne (i : I) (hi : 0 < i) : v.ray.point i e.t ≠ 0 := by
  rw [v.loc _ hi,RingHom.comp_apply]
  exact (e.loc_unit.map _).ne_zero

theorem approach : Approach b (r.f.lift ∘ v.lift) v.ray.z (r.origin.pt x) := by
  refine ⟨r.f.lift.continuous.comp_continuousOn v.cont,
    v.runs.arg.mono (fun i hi => ne v i hi),?_,?_⟩
  · apply Sol.isEmbedding.tendsto_nhds_iff.mpr
    apply tendsto_pi_nhds.mpr
    intro w
    have t := (continuous_points.mp v.runs.cont (r.a w)).tendsto 0
    rw [v.runs.start] at t
    exact (t.mono_left nhdsWithin_le_nhds).congr'
      (eventually_mem_nhdsWithin.mono fun i hi => r.point v i hi w)
  intro _
  have t := (continuous_points.mp v.runs.cont r.d).tendsto 0
  rw [v.runs.start,RingHom.comp_apply,r.one,map_one] at t
  apply (t.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [eventually_mem_nhdsWithin] with i hi
  have n := ne v i hi
  rw [v.runs.exp i n]
  rw [r.coord,map_mul] at n ⊢
  change _ = _ / wet b (r.f.lift (v.lift i)) b.t
  rw [← r.point v i hi,mul_div_cancel_left₀ _ (left_ne_zero_of_mul n)]

end Bank
end JSP1045.Prym
#print axioms JSP1045.Prym.Bank.approach
