import JSP1045.PrymBankSquare

/-! Arcs in the universal unit extension. The marking remains on the
original chart. This avoids any choice of a marking on a Laurent ring. -/
noncomputable section
set_option maxHeartbeats 270000
namespace JSP1045.Prym.Bank
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent FlagGeneration.CurveDetection
open Lattice.Chart
open scoped unitInterval

variable {S D U : Hall} {b : CurveInduction S} {e : Edge D.A U.A}

structure Arc (b : CurveInduction S) (o : Hom D b.Y.H) (z : o.ψ b.t = 0) (x : D.Pt) where
  ray : Ray (UnitAxis.R b.Y.A)
  q : space b →+* ℂ
  runs : (extended b o z).Runs ray x.toRingHom q
  lift : I → (H b).Mark
  endpt : q.comp (project b) = (H b).eval (lift 1)
  point (i : I) (hi : 0 < i) : (ray.point i).comp (UnitAxis.base b.Y.A) =
    ((H b).eval (lift i)).comp b.star.loc.ψ
  approach : Approach b lift ray.z (o.pt x)

namespace Arc
variable {o : Hom D b.Y.H} {z : o.ψ b.t = 0} {x y : D.Pt}
    (v : Arc b o z x) (w : Arc b o z y) [Current]

def up (p : D.Route x y) : (H b).Route ((H b).loc (v.lift 1)) ((H b).loc (w.lift 1)) :=
  send (project b) v.endpt w.endpt ((extended b o z).up v.runs w.runs p)

def inertia : (H b).Route ((H b).loc (v.lift 1)) ((H b).loc (v.lift 1)) :=
  send (project b) v.endpt v.endpt ((extended b o z).inertia v.runs)

end Arc

variable (r : Bank (D := D) (U := U) b e) {x y : D.Pt}
    (v : MarkedRay U e x.toRingHom) (w : MarkedRay U e y.toRingHom)

def arc : Arc b r.origin r.origin_zero x where
  ray := ⟨(compC r.embed.ambient) ∘ v.ray.point,v.ray.z⟩
  q := (U.eval (v.lift 1)).comp r.embed.openMap
  runs := by
    have p : r.embed.ambient (extended b r.origin r.origin_zero).t = e.t :=
      r.embed.power.trans (pow_one _)
    refine ⟨?_,?_,(compC r.embed.ambient).continuous.comp v.runs.cont,?_,?_⟩
    · change (v.ray.point 0).comp r.embed.ambient = _
      rw [v.runs.start,RingHom.comp_assoc,← r.embed.onFace]
      rfl
    · change (v.ray.point 1).comp r.embed.ambient = _
      rw [v.runs.finish,RingHom.comp_assoc,← r.embed.onOpen,RingHom.comp_assoc]
    · apply v.runs.arg.mono
      change {i | v.ray.point i (r.embed.ambient (extended b r.origin r.origin_zero).t) ≠ 0} ⊆ _
      rw [p]
    intro i
    change v.ray.point i (r.embed.ambient (extended b r.origin r.origin_zero).t) ≠ 0 →
      _ = v.ray.point i (r.embed.ambient (extended b r.origin r.origin_zero).t)
    rw [p]
    exact v.runs.exp i
  lift := r.f.lift ∘ v.lift
  endpt := by rw [RingHom.comp_assoc,r.project_open,Function.comp_apply,r.f.eval_lift]
  point := by
    intro i hi
    apply RingHom.ext
    intro u
    change v.ray.point i (UnitAxis.plug r.a r.unit (UnitAxis.base b.Y.A u)) = _
    rw [UnitAxis.read_base]
    exact r.point v i hi u
  approach := r.approach v

lemma sends : r.embed.Sends v.ray (r.arc v).ray :=
  ⟨fun _ => rfl,fun _ _ => by change _ = _ * ((1:ℕ) : ℂ);rw [Nat.cast_one,mul_one];rfl⟩

end JSP1045.Prym.Bank
#print axioms JSP1045.Prym.Bank.arc
