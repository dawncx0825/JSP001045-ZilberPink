import JSP1045.MarkPanel
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.ComparisonDerivative

/-! For the relative first cohomology panel it suffices to check a
single Hodge subbundle and the differential equation. In this degree
Griffiths transversality follows directly from the Hodge bounds. -/
noncomputable section
namespace JSP1045.BettiFrame.Family

open OAI.NumberTheory.Transcendence
open AlgebraicGeometry CategoryTheory Cell Groups Matrix Module Geo
open PeriodBounds.GeometricFamilies PeriodBounds.MarkedSystems

variable [Geo.Mixed] {H : Hall} {X : Cell (SchFT H.A)}
    {n : Type} [Fintype n] [DecidableEq n] {p : ℕ} [Fact p.Prime]
    {m : Marking H n X 1} {V : Panel p H n}

omit [DecidableEq n] in
private theorem inj_betti {x : (Sp H.A).pt ℂ} (b : Basis n ℚ (X.HB x ℚ 1)) :
    Function.Injective (PeriodBounds.GeometricFamilies.betti b) := by
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro v hv
  rw [Submodule.mem_bot]
  refine funext (Fintype.linearIndependent_iff.mp (cast_basis b).linearIndependent v ?_)
  rw [LinearMap.mem_ker, PeriodBounds.GeometricFamilies.betti,
      Fintype.linearCombination_apply] at hv
  exact hv

theorem first_bounds (h : m.DefinesRail V.toHodgeSystem)
    (hd : ∀ a, 0 ≤ X.deg a) (s : H.Mark) (i : ℤ) :
    (i ≤ 0 → (V.fiber s).F i = ⊤) ∧ (1 < i → (V.fiber s).F i = ⊥) := by
  let t := H.eval s
  let e := hol_pt_comp (RingHom.id_comp t)
  have a := X.isCart_bc (Sp.map t)
  rw [(h.mhs s (.id ℂ) _ e a).2 i]
  constructor
  · intro hi
    rw [F_eq_top _ _ _ hi, Submodule.comap_top]
  · intro hi
    have hz (u : (X.bch (Sp.map t)).ι) : 0 ≤ (X.bch (Sp.map t)).deg u := hd u
    rw [F_eq_bot_of_lt _ _ _ (fun u => by have := hz u; omega), Submodule.comap_bot]
    exact LinearMap.ker_eq_bot.mpr ((a.bijective_pullB ℂ 1 e).injective.comp (inj_betti _))

theorem first_griff (h : m.DefinesRail V.toHodgeSystem)
    (hd : ∀ a, 0 ≤ X.deg a) : V.Griff := by
  intro g i v w dv hv
  by_cases hi : i ≤ 1
  · rw [(first_bounds h hd _ _).1 (by omega)]
    exact Submodule.mem_top
  have hz : v =ᶠ[nhds (0 : ℂ)] fun _ => 0 := hv.mono fun z hz => by
    rw [(first_bounds h hd _ _).2 (by omega), Submodule.mem_bot] at hz
    exact hz
  have he : w = 0 := (dv.congr_of_eventuallyEq hz.symm).unique (hasDerivAt_const _ _)
  rw [he]
  exact Submodule.zero_mem _

theorem first_sound (h : m.DefinesRail V.toHodgeSystem)
    (hd : ∀ a, 0 ≤ X.deg a) (fit : ∃ ω, V.Fits ω)
    (alg : ∃ f, V.Projector 1 f) : V.Sound := by
  refine ⟨fit.choose_spec.cont, fit, ?_, first_griff h hd⟩
  intro i
  rcases lt_trichotomy i 1 with hi|rfl|hi
  · refine ⟨1, one_mul _, fun s => ?_⟩
    rw [(first_bounds h hd _ _).1 (by omega), Matrix.map_one _ (_root_.map_zero _) (_root_.map_one _),
      Matrix.mul_one]
    exact (LinearMap.range_eq_top.mpr
      (Matrix.mulVec_surjective_iff_isUnit.mpr (V.P s).isUnit)).symm
  · exact alg
  · refine ⟨0, zero_mul _, fun s => ?_⟩
    rw [(first_bounds h hd _ _).2 hi]
    simp

theorem marked_sound {I : Type} [Finite I] {P : SNC H.A}
    {u : I → (SFT.base (Sp H.A) ⟶ P.U)} {q : Marking H n (P.U.markCell u) 1}
    (h : q.DefinesRail V.toHodgeSystem) (fit : ∃ ω, V.Fits ω)
    (alg : ∃ f, V.Projector 1 f) : V.Sound := by
  apply first_sound h _ fit alg
  rintro (a|a)
  · exact zero_le_one
  · exact le_rfl

end JSP1045.BettiFrame.Family
#print axioms JSP1045.BettiFrame.Family.marked_sound

