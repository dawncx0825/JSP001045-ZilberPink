/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math (OpenAI and contributors), localizing the marking of
https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/HodgeMetric/MarkingExistence.lean
to a parameter space and arbitrary Hall chart over a variable family of open disks.
-/
import JSP1045.PrymDiskLimit
import JSP1045.PrymDivChartLog
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux.LogSectors
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.CompatibleMaps

noncomputable section
set_option maxHeartbeats 160000
namespace JSP1045.Prym.Disk.Uniform
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix
open OAI.AlgebraicGeometry.ZilberPink Coefficients
open Filter _root_.Topology Metric
variable {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X]
    {H : Hall} {r : X → ℝ} {n : Type} [DecidableEq n] [Fintype n]

def sector {X : Type} (r : X → ℝ) : Set (X × ℂ) := {p | ‖Puiseux.q p.2‖ < r p.1}

lemma open_sector (c : Continuous r) : IsOpen (sector r) :=
  isOpen_lt (Puiseux.continuous_q.norm.comp continuous_snd) (c.comp continuous_fst)

lemma simple_sector (c : Continuous r) (hr : ∀ x, 0 < r x) : SimplyConnectedSpace (sector r) :=
  Puiseux.simplyConnected_sectors c hr

theorem lift_sector [LocallyPathConnectedSpace X] (c : Continuous r) (hr : ∀ x, 0 < r x) (g : X × ℂ → H.Pt)
    (hg : ∀ p ∈ sector r, ContinuousAt g p) :
    ∃ a : X → ℂ → H.Mark, ∀ x z, ‖Puiseux.q z‖ < r x →
      ContinuousAt (Function.uncurry a) (x,z) ∧ H.loc (a x z) = g (x,z) := by
  classical
  let S := sector r
  have := simple_sector c hr
  have o : IsOpen S := open_sector c
  have := o.locallyPathConnectedSpace
  let f : C(S,H.Pt) := ⟨_,(show ContinuousOn g S from
    fun p hp => (hg p hp).continuousWithinAt).domRestrict⟩
  obtain ⟨s⟩ := (inferInstance : Nonempty S)
  obtain ⟨x,hx⟩ := H.surjective (f s)
  obtain ⟨u,⟨-,eq⟩,_⟩ := H.covering.existsUnique_continuousMap_lifts f s x hx
  let a (p : X × ℂ) := if h : p ∈ S then u ⟨p,h⟩ else H.zero
  have ca : ContinuousOn a S := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine u.continuous.congr fun p => ?_
    change u p = a p.val
    unfold a
    rw [dite_eq_left p.prop]
  refine ⟨Function.curry a,fun y z h => ⟨ca.continuousAt (o.mem_nhds h),?_⟩⟩
  change H.loc (a (y,z)) = _
  unfold a; rw [dite_eq_left (show (y,z) ∈ S from h),← Function.comp_apply (f := H.loc),eq]
  rfl

theorem common_turn (c : Continuous r) (hr : ∀ x, 0 < r x) (V : Coeff H n) (good : V.Good) (a : X → ℂ → H.Mark)
    (ct : ∀ x z, ‖Puiseux.q z‖ < r x → ContinuousAt (Function.uncurry a) (x,z))
    (eq : ∀ x z, ‖Puiseux.q z‖ < r x → H.loc (a x z) = H.loc (a x (z+1))) :
    ∃ T : GL n ℚ, ∀ x z, ‖Puiseux.q z‖ < r x → (V.P (a x (z+1))).val =
      T.val.map (algebraMap ℚ ℂ) * (V.P (a x z)).val := by
  have := simple_sector c hr
  classical
  let S := sector r
  have ca : ContinuousOn (Function.uncurry a) S := fun p hp => (ct _ _ hp).continuousWithinAt
  let s : C(S,H.Mark) := ⟨_,ca.domRestrict⟩
  let t : C(S,H.Mark) := ⟨_,ca.comp_continuous
    (continuous_subtype_val.fst.prodMk (continuous_subtype_val.snd.add (continuous_const (y := (1:ℂ)))))
      (fun p => by change ‖Puiseux.q (p.val.2 + 1)‖ < r p.val.1;rw [Puiseux.q_add_one];exact p.prop)⟩
  have e (p : S) : H.loc (s p) = H.loc (t p) := eq _ _ p.prop
  obtain ⟨v⟩ := (inferInstance : Nonempty S)
  refine ⟨V.shift _ _ (e v),fun x z h => ?_⟩
  rw [← V.toArithmeticSystem.shift_eq s t e ⟨(x,z),h⟩ v,good.P_eq _ _ (eq x z h)]
  rfl

end JSP1045.Prym.Disk.Uniform
#print axioms JSP1045.Prym.Disk.Uniform.lift_sector
#print axioms JSP1045.Prym.Disk.Uniform.common_turn
