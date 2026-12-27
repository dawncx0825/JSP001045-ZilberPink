import JSP1045.PrymArcBase

/-! One comparison over a single section implies the links for all
edges whose origins factor through that section. -/
noncomputable section
set_option maxHeartbeats 430000
namespace JSP1045.Prym.Bank
open Matrix OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent HodgeMetric
open Lattice.Chart Filter _root_.Topology FlagGeneration.CurveDetection
open scoped unitInterval
local notation "η" => algebraMap ℚ ℂ
local notation "ρ" => algebraMap ℚ ℚ_[2]
variable [Current] {S J D U : Hall} {b : CurveInduction S} {o : Hom J b.Y.H}
    {n m : Type} [DecidableEq n] [Fintype n] [Fintype m] [DecidableEq m]
    {V : Coeff (H b) n} {Y : Panel 2 J m} {z : o.ψ b.t = 0}
    {e : Edge D.A U.A} (r : Bank (D := D) (U := U) b e)
    (g : Pass D J) (h : r.origin = o.comp g.toHom)

def above (z : o.ψ b.t = 0) (s : D.Mark) (v : MarkedRay U e (D.loc s).toRingHom) :
    Arc b o z (J.loc (g.lift s)) :=
  (r.arc (x := D.loc s) v).base z g h (g.loc_lift s).symm

lemma above_up (z : o.ψ b.t = 0) (s t : D.Mark)
    (v : MarkedRay U e (D.loc s).toRingHom) (w : MarkedRay U e (D.loc t).toRingHom)
    (p : D.Route (D.loc s) (D.loc t)) :
    (r.above g h z s v).up (r.above g h z t w) (g.sendLift s t p) =
      r.f.sendLift _ _ (v.up w p) := by
  rw [r.up (x := D.loc s) (y := D.loc t) v w]
  exact Arc.base_up z g h _ _ _ _ p

def link_over (R : Section (b := b) o z V Y)
    (equiv : ∀ s t a, V.P t = GeneralLinearGroup.map η (V.shift s t a) * V.P s) :
    Link e (V.pull r.f) (Hom.id D) (Y.pull g) where
  dR := R.dR.map g.ψ
  filt s p := by
    rw [g.eval_matrix]
    exact R.filt (g.lift s) p
  β s v := (R.img (g.lift s)).row (r.above g h z s v)
  onto s v := (R.img _).onto (r.above g h z s v) (R.onto _)
  ar s t v w p := by
    rw [Hom.id_send]
    obtain ⟨a,d,hp⟩ := R.ar _ _ (g.sendLift s t p)
    have q := (R.img _).move equiv (R.img _) a (r.above g h z s v)
      d (r.above g h z t w) _ _ hp
    erw [r.above_up g h z s t v w p] at q
    exact q
  cmp s v := by
    rw [g.eval_matrix]
    exact (R.img _).cmp (r.above g h z s v)
  turn s v T hv := by
    let a := r.above g h z s v
    have k : (V.tr _ _ a.inertia).val = T.map ρ := by
      have eq := r.inertia (x := D.loc s) v
      have eu : a.inertia = (r.arc (x := D.loc s) v).inertia := by
        unfold Arc.inertia
        apply congrArg
        let f := baseSquare (b := b) z g h r.origin_zero
        let q := r.arc (x := D.loc s) v
        have e₁ : f.Sends q.ray a.ray :=
          ⟨fun _ => rfl,fun _ _ => by rw [show f.e = 1 from rfl,Nat.cast_one,mul_one];rfl⟩
        have e₂ : f.Sends (q.ray.turn 1) (a.ray.turn 1) :=
          ⟨fun _ => rfl,fun _ _ => by rw [show f.e = 1 from rfl,Nat.cast_one,mul_one];rfl⟩
        have u := f.send_up q.runs (q.runs.turn 1) a.runs (a.runs.turn 1)
          (congrArg Sol.toRingHom (g.loc_lift s).symm) (congrArg Sol.toRingHom (g.loc_lift s).symm)
          rfl rfl e₁ e₂ (.refl _)
        erw [send_refl] at u
        exact u.symm.trans (send_id _)
      change (V.tr _ _ a.inertia).val = _
      erw [eu,← eq]
      exact hv
    exact a.inertia_weight V equiv (R.img _).faces (R.img _).nil (R.img _).β
      (R.img _).kill (Y.fiber (g.lift s)).W (R.weight _) T k

end JSP1045.Prym.Bank
#print axioms JSP1045.Prym.Bank.link_over
