import JSP1045.PrymNodeBetti
import Mathlib.Algebra.Module.LinearMap.Rat

/-! Transport the actual relative cell along a homeomorphism of its split model. -/
noncomputable section
namespace JSP1045.Prym.Central
open AlgebraicGeometry CategoryTheory Function Set
open OAI.NumberTheory.Transcendence Betti Cell
attribute [local instance] MarkArtin.kit
  Spread.BasicFacts.assemblyStep Analytic.Connectivity.assemblyStep
  Effective.EffQE.assemblyStep Effective.DNF.assemblyStepQE Geo.SATopology.assemblyStep
  Betti.AnRegular.assemblyStep TopSite.LocalSlice.assemblyStep BettiExcision.assemblyStep

variable {T : Scheme.{0}} {X : SFT T} {L : X.X.Line} {s : X.X.Raw}
    (D : DoubleCover L (s^2)) (hs : L.Reg s)

theorem move_relative (z : T.pt ℂ) {Y : Type} [TopologicalSpace Y]
    (g : (total D hs).pt z ≃ₜ Y) (d : C(Y,Y))
    (h : ∀ v, g ((switch D hs).an z v) = d (g v)) :
    ∃ j : (Cell.pair (glue D hs)).HB z ℚ 1 →ₗ[ℚ] cohom ℚ Y 1,
      Injective j ∧ ∀ y, y ∈ range j ↔ pullH ℚ d 1 y = -y := by
  obtain ⟨f,hf,r⟩ := relative D hs z 1
  let m := pairB z ℚ 1 (glue D hs)
  let k : C((total D hs).pt z,Y) := ⟨g,g.continuous⟩
  let b := LinearEquiv.ofBijective _ (pullH_bijective ℚ k g.isHomeomorph 1)
  let a := (switch D hs).an z
  have eq : k.comp a = d.comp k := ContinuousMap.ext h
  have comm (y) : pullH ℚ a 1 (b y) = b (pullH ℚ d 1 y) :=
    (pullH_comp_apply ℚ k a y).symm.trans
      ((congrArg (fun l => pullH ℚ l 1 y) eq).trans (pullH_comp_apply ℚ d k y))
  refine ⟨b.symm.toLinearMap.comp (f.toRatLinearMap.comp m.toLinearMap),
    b.symm.injective.comp (hf.comp m.injective),fun y => ?_⟩
  have iff : b y ∈ range f ↔ pullH ℚ d 1 y = -y := by
    rw [r]
    change pullH ℚ a 1 (b y) = -b y ↔ _
    rw [comm,← map_neg,b.injective.eq_iff]
  rw [← iff]
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨m x,(b.apply_symm_apply _).symm⟩
  · rintro ⟨x,hx⟩
    obtain ⟨v,rfl⟩ := m.surjective x
    exact ⟨v,b.symm_apply_eq.mpr hx⟩

end JSP1045.Prym.Central
#print axioms JSP1045.Prym.Central.move_relative
