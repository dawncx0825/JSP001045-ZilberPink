import JSP1045.PrymBankRay
import JSP1045.PrymSailSquare
import JSP1045.PrymLimitMark

/-! Restrict an extended arc to an initial subinterval. The new endpoint
is evaluated by localization, with its original marking. -/
noncomputable section
set_option maxHeartbeats 290000
namespace JSP1045.Prym.Bank.Arc
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent FlagGeneration.CurveDetection
open Lattice.Chart Filter _root_.Topology Set
open scoped unitInterval
variable {S D : Hall} {b : CurveInduction S} {o : Hom D b.Y.H}
    {z : o.ψ b.t = 0} {x : D.Pt} (v : Arc b o z x)

lemma positive (i : I) (h : 0 < i) : IsUnit (v.ray.point i (extended b o z).t) := by
  change IsUnit (v.ray.point i (UnitAxis.base b.Y.A b.t * UnitAxis.v b.Y.A))
  rw [map_mul]
  exact IsUnit.mul ((RingHom.congr_fun (v.point i h) b.t).symm ▸
    (b.star.inlet.unit.map ((H b).eval (v.lift i))) :
      IsUnit ((v.ray.point i).comp (UnitAxis.base b.Y.A) b.t))
    ((UnitAxis.unit _).map _)

def tip (i : I) (h : 0 < i) := (extended b o z).unlock (v.ray.point i) (v.positive i h)

lemma tip_eq (i : I) (h : 0 < i) : (v.tip i h).comp (extended b o z).loc = v.ray.point i :=
  (extended b o z).unlock_comp _ _

lemma tip_project (i : I) (h : 0 < i) : (v.tip i h).comp (project b) = (H b).eval (v.lift i) := by
  apply b.star.surj
  rw [RingHom.comp_assoc,project_eq,← v.point i h]
  exact (RingHom.comp_assoc _ _ _).symm.trans (congrArg (fun f => f.comp (UnitAxis.base b.Y.A))
    (v.tip_eq i h))

def short (u : I) : Ray (extended b o z).A :=
  ⟨fun i => v.ray.point (u*i),fun i => v.ray.z (u*i)⟩

lemma short_runs (u : I) (h : 0 < u) :
    (extended b o z).Runs (v.short u) x.toRingHom (v.tip u h) where
  start := by simp [short,v.runs.start]
  finish := by simpa only [short,mul_one] using (v.tip_eq u h).symm
  cont := v.runs.cont.comp (continuous_const.mul continuous_id)
  arg := v.runs.arg.comp (continuous_const.mul continuous_id).continuousOn (fun _ k => k)
  exp i := v.runs.exp _

lemma short_r (u : I) (hu : 0 < u) : Tendsto (fun i : I => u*i) (𝓝[>] 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,eventually_mem_nhdsWithin.mono fun i hi =>
    show (0:ℝ) < (u:ℝ)*(i:ℝ) from mul_pos hu hi⟩
  simpa only [Pi.mul_apply,id_eq,mul_zero] using!
    ((continuous_const (y := u)).mul (continuous_id (X := I))).continuousWithinAt
      (x := 0) (s := Ioi 0) |>.tendsto

def cut (u : I) (hu : 0 < u) : Arc b o z x where
  ray := v.short u
  q := v.tip u hu
  runs := v.short_runs u hu
  lift i := v.lift (u*i)
  endpt := by rw [mul_one];exact v.tip_project u hu
  point i hi := v.point _ (show (0:ℝ) < (u:ℝ)*(i:ℝ) from mul_pos hu hi)
  approach := by
    have c : ContinuousOn (fun i : I => u*i) (Ioi 0) :=
      (continuous_const.mul continuous_id).continuousOn
    have m : MapsTo (fun i : I => u*i) (Ioi 0) (Ioi 0) :=
      fun i hi => show (0:ℝ) < (u:ℝ)*(i:ℝ) from mul_pos hu hi
    exact ⟨v.approach.cont.comp c m,v.approach.log.comp c m,
      v.approach.lim.comp (short_r u hu),fun h => (v.approach.ratio h).comp (short_r u hu)⟩

end JSP1045.Prym.Bank.Arc
#print axioms JSP1045.Prym.Bank.Arc.cut
