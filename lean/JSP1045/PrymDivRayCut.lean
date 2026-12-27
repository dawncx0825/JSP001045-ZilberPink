import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.Degeneration
import OAI.AlgebraicGeometry.ZilberPink.Tangent.InertiaLimit

/-! Cutting a marked normal ray at a positive parameter does not
change its arithmetic inertia matrix in the given marking. -/
noncomputable section
namespace JSP1045.Prym.RayCut
open Matrix OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection
open scoped unitInterval
variable {H U : Hall} {e : Edge H.A U.A} {x : H.Pt}
    (a : MarkedRay U e x.toRingHom)

def short (u : I) : Ray e.A := ⟨fun t => a.ray.point (u*t),fun t => a.ray.z (u*t)⟩

lemma runs (u : I) (h : 0 < u) :
    e.Runs (short a u) x.toRingHom (U.eval (a.lift u)) where
  start := by simp [short,a.runs.start]
  finish := by simp [short,a.loc u h]
  cont := a.runs.cont.comp (continuous_const.mul continuous_id)
  arg := a.runs.arg.comp (continuous_const.mul continuous_id).continuousOn (fun _ k => k)
  exp t := a.runs.exp _

variable [Current] {n : Type} [Fintype n] [DecidableEq n] (V : ArithmeticSystem 2 U n)

theorem same (u : I) (h : 0 < u) :
    V.tr (a.lift u) (a.lift u) (e.inertia (runs a u h)) =
      V.tr _ _ a.inertia := by
  let d := Set.Icc.convexComb u 1
  have dc : Continuous d := Set.Icc.continuous_convexComb _ _
  have dh (t : I) : 0 < d t := lt_of_lt_of_le h (Set.Icc.le_convexComb unitInterval.le_one' t)
  let p : Path (a.lift u) (a.lift 1) := {
    toFun := a.lift ∘ d
    continuous_toFun := a.cont.comp_continuous dc dh
    source' := by simp [d]
    target' := by simp [d]
  }
  have tr (k : ℤ) :
      V.tr (a.lift u) (a.lift 1)
        (e.up ((runs a u h).turn k) (a.runs.turn k) (.refl _)) = 1 := by
    refine Eq.trans ?_ (V.tr_sail _ _ (.mk p))
    apply congrArg (V.tr _ _)
    rw [← Tangent.sail_refl]
    refine Eq.trans ?_ (sail_forget U (p.map U.loc.continuous))
    apply e.up_sail _ _ _ _ (fun i => (short a (d i)).turn k)
    · simp [d]
    · have eq : short a 1 = a.ray := by ext <;> simp [short]
      simp [d,eq]
    · exact fun i => (runs a _ (dh i)).turn k
    · have ct : Continuous (fun z : I × I => d z.1 * z.2) :=
        (dc.comp continuous_fst).mul continuous_snd
      exact ⟨a.runs.cont.comp ct,(a.runs.arg.comp ct.continuousOn (fun _ k => k)).add
        continuousOn_const⟩
  have tr₀ : V.tr (a.lift u) (a.lift 1)
      (e.up (runs a u h) a.runs (.refl _)) = 1 := by
    exact (congrArg (V.tr _ _) (Edge.up_congr _ _ (runs a u h) a.runs
      (Edge.turn_zero _) (Edge.turn_zero _) (.refl _))).symm.trans (tr 0)
  have eq : (e.inertia (runs a u h)).trans
      (e.up ((runs a u h).turn 1) (a.runs.turn 1) (.refl _)) =
      (e.up (runs a u h) a.runs (.refl _)).trans (e.inertia a.runs) := by
    rw [Edge.inertia,Edge.inertia,← e.up_trans,← e.up_trans]
  have z := congrArg (V.tr (a.lift u) (a.lift 1)) eq
  erw [V.tr_trans _ (a.lift u),V.tr_trans _ (a.lift 1),tr,tr₀,one_mul,mul_one] at z
  exact z

end JSP1045.Prym.RayCut
#print axioms JSP1045.Prym.RayCut.same
