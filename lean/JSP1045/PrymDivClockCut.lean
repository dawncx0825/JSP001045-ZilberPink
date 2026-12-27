import JSP1045.PrymDivBasicExists
import JSP1045.PrymDivRayCut

/-! Truncating a positive radial mark preserves *all* tangential
loop matrices. This permits the use of a common clock radius. -/
noncomputable section
namespace JSP1045.Prym.RayCut
open Matrix Filter _root_.Topology OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection
open scoped unitInterval
variable {H U : Hall} {e : Edge H.A U.A} {x : H.Pt}
    (a : MarkedRay U e x.toRingHom)

lemma pos_mul {u v : I} (h : 0 < u) (k : 0 < v) : 0 < u*v :=
  show 0 < (u:ℝ)*v from mul_pos (show 0 < u.val from h) (show 0 < v.val from k)

def clip (u : I) (h : 0 < u) : MarkedRay U e x.toRingHom where
  ray := short a u
  lift t := a.lift (u*t)
  cont := a.cont.comp (continuous_const.mul continuous_id).continuousOn (fun _ k => pos_mul h k)
  loc _ k := a.loc _ (pos_mul h k)
  runs := by rw [mul_one]; exact runs a u h

lemma clip_positive {R : ℝ} (r : Bank.Positive a R) (u : I) (h : 0 < u) :
    Bank.Positive (clip a u h) ((u:ℝ)*R) := by
  constructor <;> intro i
  · change a.ray.point (u*i) e.t = _
    rw [r.1,show ((u*i:I):ℝ) = u.val*i.val from rfl,mul_comm u.val i.val,mul_assoc]
  change a.ray.z (u*i) = _
  rw [r.2,show ((u*i:I):ℝ) = u.val*i.val from rfl,mul_comm u.val i.val,mul_assoc]

lemma clip_limit {u : I} (h : 0 < u) :
    Tendsto (fun t : I => u*t) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,eventually_mem_nhdsWithin.mono fun _ k => pos_mul h k⟩
  exact ((continuous_const.mul continuous_id).tendsto' (0:I) 0 (mul_zero u)).mono_left
    nhdsWithin_le_nhds

variable [Current] {n : Type} [Fintype n] [DecidableEq n] (V : ArithmeticSystem 2 U n)

theorem clip_up (u : I) (h : 0 < u) (q : H.Route x x) :
    V.tr _ _ ((clip a u h).up (clip a u h) q) = V.tr _ _ (a.up a q) := by
  let b := clip a u h
  let d := Set.Icc.convexComb (u*1) 1
  have dc : Continuous d := Set.Icc.continuous_convexComb _ _
  have dh (t : I) : 0 < d t := lt_of_lt_of_le (pos_mul h zero_lt_one)
    (Set.Icc.le_convexComb unitInterval.le_one' t)
  let p : Path (b.lift 1) (a.lift 1) := {
    toFun := a.lift ∘ d
    continuous_toFun := a.cont.comp_continuous dc dh
    source' := by simp [d,b,clip]
    target' := by simp [d]
  }
  have tr : V.tr (b.lift 1) (a.lift 1) (b.up a (.refl _)) = 1 := by
    refine Eq.trans ?_ (V.tr_sail _ _ (.mk p))
    apply congrArg (V.tr _ _)
    change e.up b.runs a.runs (.refl _) = _
    rw [← Tangent.sail_refl]
    refine Eq.trans ?_ (sail_forget U (p.map U.loc.continuous))
    apply e.up_sail _ _ _ _ (fun i => short a (d i))
    · simp [d,b,clip]
    · have eq : short a 1 = a.ray := by ext <;> simp [short]
      simp [d,eq]
    · exact fun i => runs a _ (dh i)
    · have ct : Continuous (fun z : I × I => d z.1 * z.2) :=
        (dc.comp continuous_fst).mul continuous_snd
      exact ⟨a.runs.cont.comp ct,a.runs.arg.comp ct.continuousOn (fun _ k => k)⟩
  have eq : (b.up b q).trans (b.up a (.refl _)) = (b.up a (.refl _)).trans (a.up a q) := by
    refine (e.up_trans b.runs b.runs a.runs q (.refl _)).symm.trans ?_
    refine Eq.trans ?_ (e.up_trans b.runs a.runs a.runs (.refl _) q)
    exact congrArg (e.up b.runs a.runs)
      ((Site.FPath.trans_refl q).trans (Site.FPath.refl_trans q).symm)
  have z := congrArg (V.tr (b.lift 1) (a.lift 1)) eq
  erw [V.tr_trans _ (b.lift 1),V.tr_trans _ (a.lift 1),tr,one_mul,mul_one] at z
  exact z

end JSP1045.Prym.RayCut
#print axioms JSP1045.Prym.RayCut.clip_up
