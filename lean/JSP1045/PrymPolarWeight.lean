import JSP1045.PrymPolarFiber
import OAI.NumberTheory.Transcendence.Groups.Hodge.BoundsProj

/-! The same pure weight passes to a subpanel of the compact family. -/
noncomputable section
namespace JSP1045.Prym.Polar
open AlgebraicGeometry CategoryTheory Matrix Module
open OAI.NumberTheory.Transcendence Cell MumfordTate Groups PeriodBounds.GeometricFamilies
  PeriodBounds.MarkedSystems BettiFrame
attribute [local instance] inputMixed inputComparison inputFrame
  Effective.EffQE.assemblyStep Effective.DNF.assemblyStepQE Geo.SATopology.assemblyStep
  Betti.AnRegular.assemblyStep Cell.HBFinite.assemblyStep

open Geo BettiFrame.Family
variable {H : Hall} {n : Type} [Fintype n] [DecidableEq n]
  (D : SchFT H.A) [Smooth D.π] [IsProjective D.π]

private theorem compact_weight {s : H.Mark}
    {b : Basis n ℚ ((single D).HB (H.seat (H.loc s)) ℚ 1)} {M : MHS n}
    (h : FitsMHS _ b M) (w : ℤ) :
    M.W w = if 1 ≤ w then ⊤ else ⊥ := by
  let a := Sp.map (H.eval s)
  let e := hol_pt_comp (RingHom.id_comp (H.eval s))
  have : IsProjective (D.baseChange a).π :=
    IsProjective.of_isPullback (D.cart a).pb inferInstance
  have : Smooth (D.baseChange a).π :=
    MorphismProperty.of_isPullback (D.cart a).pb (inferInstanceAs (Smooth D.π))
  let p := Along.singleCart (D.cart a)
  have hp := Along.isCart_singleCart (D.cart a)
  rw [(h (.id ℂ) p e hp).1 w]
  split
  · rw [projective_W_top _ _ _ ‹1 ≤ w›, Submodule.comap_top]
  · rw [projective_W_bot _ _ _ (lt_of_not_ge ‹¬1 ≤ w›), Submodule.comap_bot]
    exact LinearMap.ker_eq_bot.mpr
      ((hp.bijective_pullB ℂ 1 e).injective.comp (betti_bijective b).injective)


variable {p : ℕ} [Fact p.Prime] {l : Type} [Fintype l] [DecidableEq l]
    {V : Panel p H n} {W : Panel p H l}
    {m : Marking H n (single D) 1} {d : Basis n H.A ((single D).HN 1)}

theorem sub_weight (frame : m.DefinesPeriodFrame d V) (f : W.Map V)
    (inj : f.Mono) (x : H.Mark) (r : ℤ) :
    (W.fiber x).W r = if 1 ≤ r then ⊤ else ⊥ := by
  let b := f.β.map (algebraMap ℚ ℂ)
  have hi : Function.Injective b.mulVec := (f.β.injective_mulVec_map_iff _).mpr inj
  have e := (MHS.sys_isHom.mpr (f.morph x)).comap_W_of_mono
    (W.fiber x).sys_hasMHS.isMHS.exhausts hi r
  rw [(W.fiber x).sys_hasMHS.W_eq, (V.fiber x).sys_hasMHS.W_eq,
    compact_weight D (frame.mhs x) r] at e
  rw [← e]
  split
  · rw [Submodule.comap_top]
  · rw [Submodule.comap_bot]; exact LinearMap.ker_eq_bot.mpr (show Function.Injective b.mulVecLin from hi)

end JSP1045.Prym.Polar
#print axioms JSP1045.Prym.Polar.sub_weight
