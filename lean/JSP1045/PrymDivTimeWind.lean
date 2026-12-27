import JSP1045.PrymDivTimeBetti
import JSP1045.PrymDivTimeTail
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.LegendreData

/-! Rotate at the end of a short ray in a prescribed meridian chart.
The relative marking gives the rational conjugacy. -/
noncomputable section
namespace JSP1045.Prym.Cusp
open Matrix Filter _root_.Topology OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Tangent Coefficients LegendreFamily
open FlagGeneration.CurveDetection
open scoped unitInterval
local notation "tail" => 𝓝[>] (0:I)
local notation "η" => algebraMap ℚ ℂ
local notation "ρ" => algebraMap ℚ ℚ_[2]
variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {H U : Hall} {e : Edge H.A U.A} {x : H.Pt}

theorem time_wind (p : Pass U (line E).H) (t : p.ψ ((line E).X ()) = e.loc e.t)
    (d : MarkedRay U e x.toRingHom) {n : Type} [Fintype n] [DecidableEq n]
    (Y : ArithmeticSystem 2 (line E).H n)
    {A : ℂ → (line E).H.Mark} {T : GL n ℚ}
    (m : Meridian Y A (GeneralLinearGroup.map η T))
    (ea : coord ∘ A =ᶠ[high] q) :
    ∀ᶠ i in tail,
      ∃ (h : (line E).H.loc (p.lift (d.lift i)) = (line E).H.loc (A (d.ray.z i))),
      let D := Y.shift _ _ h
      ∃ l : Path ((line E).H.loc (p.lift (d.lift i))) ((line E).H.loc (p.lift (d.lift i))),
        (∀ s : I, l s ((line E).X ()) = d.ray.point i e.t * Puiseux.q (s:ℝ)) ∧
        (Y.tr _ _ ((line E).H.sail (.mk l)))⁻¹ = GeneralLinearGroup.map ρ (D⁻¹ * T * D) := by
  have ht := high_argument d
  filter_upwards [eventually_mem_nhdsWithin,ht.eventually ea,ht.eventually m.period,
    ht.eventually (high_angle (m.cont.and ea))] with i hi ai per all
  let z := d.ray.z i
  have time : Puiseux.q z = d.ray.point i e.t := d.runs.exp i (gate d i hi)
  have st : coord (p.lift (d.lift i)) = coord (A z) := by
    change coord (A z) = q z at ai
    rw [ai,show q z = Puiseux.q z from q_eq_exp _,time]
    unfold coord
    rw [p.eval_lift,RingHom.comp_apply,t,d.loc i hi,RingHom.comp_apply]
  let c : Path (A z) (A (z+1)) := {
    toFun := fun s => A (z + (s:ℝ))
    continuous_toFun := continuous_iff_continuousAt.mpr fun s =>
      (all s).1.comp (f := fun t : I => z + (t:ℝ)) (by fun_prop)
    source' := by simp
    target' := by simp
  }
  obtain ⟨k,eq⟩ := per
  have inj : Function.Injective (GeneralLinearGroup.map (n := n) η) :=
    Units.map_injective (Matrix.map_injective (η).injective)
  have v : Y.shift _ _ k = T := inj eq
  obtain ⟨l,read,h⟩ := hoop Y c (loc_of_eq st) k
  refine ⟨loc_of_eq st,l,?_,by rw [← v];exact h⟩
  intro s
  rw [read]
  change coord (A (z + (s:ℝ))) = _
  have es : coord (A (z + (s:ℝ))) = Puiseux.q (z + (s:ℝ)) :=
    (all s).2.trans (q_eq_exp _)
  rw [es,Puiseux.q_add,time]

end JSP1045.Prym.Cusp
#print axioms JSP1045.Prym.Cusp.time_wind
