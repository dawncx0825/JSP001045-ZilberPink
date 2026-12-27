import OAI.AlgebraicGeometry.ZilberPink.Period.TransitionBound
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.ClosingPaths
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PathAction

/-! Trivialization to dyadic level four. Continuous transport at a single
marking suffices. We do not assume the chosen dyadic basis is integral. -/
noncomputable section
namespace JSP1045

open AlgebraicGeometry Filter Topology Matrix
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink.Period
open scoped Matrix.Norms.Elementwise

variable {H J : Hall} {n : Type} [Fintype n] [DecidableEq n]
    (V : ArithmeticSystem 2 H n)

/-- The stabilizer of a single geometric point in a finite étale cover
acts trivially modulo four. -/
theorem four_neighborhood (s : H.Mark) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra H.A A) (_ : Algebra.Etale H.A A)
      (_ : Module.Finite H.A A) (a : Sol (H.loc s).toRingHom A),
      ∀ p : H.Route (H.loc s) (H.loc s), p.sol a = a → ‖(V.tr s s p).val - 1‖ ≤ 1/4 := by
  let P := H.Route (H.loc s) (H.loc s)
  let r : P := .refl _
  let U : Set P := {p | ‖(V.tr s s p).val - 1‖ < 1/4}
  have hu : U ∈ 𝓝 r := by
    apply (isOpen_lt ((Units.continuous_val.comp (V.continuous_tr s s)).sub continuous_const).norm
      continuous_const).mem_nhds
    change ‖(V.tr s s (.refl _)).val - 1‖ < 1/4
    rw [V.tr_refl,Units.val_one,sub_self,norm_zero]
    norm_num
  obtain ⟨A,_,_,_,_,a,ha⟩ := Site.FPath.nhds_basis_sol r hu
  refine ⟨A,_,_,inferInstance,inferInstance,EtalePathAction.read _ a,fun p hp => le_of_lt (ha p ?_)⟩
  apply (EtalePathAction.read (H.loc s).toRingHom).injective
  have q := EtalePathAction.sol_read (x := (H.loc s).toRingHom) (y := (H.loc s).toRingHom) p a
  refine q.symm.trans (hp.trans ?_)
  exact congrArg _ (DFunLike.congr_fun Site.FPath.trSol_refl a).symm

private theorem fixed_of_factor {A : Type} [CommRing A] [Algebra H.A A]
    [Algebra.Etale H.A A] [Module.Finite H.A A]
    {s : H.Mark} {a : Sol (H.loc s).toRingHom A} (f : Pass J H)
    (e : f.lift J.zero = s) (g : A →+* J.A)
    (hg : g.comp (algebraMap H.A A) = f.ψ) (h : J.a.toRingHom.comp g = a.toRingHom)
    (r : J.Anchor) :
    (V.pull f).onAnchor r = V.tr s s
      (f.send ((f.loc_lift _).symm.trans (congrArg H.loc e))
        ((f.loc_lift _).symm.trans (congrArg H.loc e)) r) ∧
    (f.send ((f.loc_lift _).symm.trans (congrArg H.loc e))
        ((f.loc_lift _).symm.trans (congrArg H.loc e)) r).sol a = a := by
  subst s
  refine ⟨rfl,?_⟩
  let b : Sol (J.loc J.zero).toRingHom J.A := ⟨(J.loc J.zero).toRingHom,fun _ => rfl⟩
  have eb : (r.sol b) = b := Sol.ext fun i => (r.sol b).commutes i
  have ea : a.toRingHom = b.toRingHom.comp g := by
    change _ = (J.loc J.zero).toRingHom.comp g
    rw [J.loc_zero,h]
  have ex := f.sol_send (f.loc_lift J.zero).symm (f.loc_lift J.zero).symm g hg r a b ea
  rw [eb,← ea] at ex
  exact Sol.ext (RingHom.congr_fun ex)

/-- Any refinement through the chosen sheet has level four, for all
arithmetic paths and all markings, including the non-archimedean transport. -/
theorem four_of_factor {A : Type} [CommRing A] [Algebra H.A A]
    [Algebra.Etale H.A A] [Module.Finite H.A A]
    {s : H.Mark} {a : Sol (H.loc s).toRingHom A}
    (ha : ∀ p : H.Route (H.loc s) (H.loc s), p.sol a = a → ‖(V.tr s s p).val - 1‖ ≤ 1/4)
    (f : Pass J H) (e : f.lift J.zero = s) (g : A →+* J.A)
    (hg : g.comp (algebraMap H.A A) = f.ψ) (h : J.a.toRingHom.comp g = a.toRingHom) :
    LevelFour (V.pull f) := by
  intro u v p
  obtain ⟨eq,fix⟩ := fixed_of_factor V f e g hg h (J.moor u v p)
  rw [← ArithmeticSystem.onAnchor_moor,eq]
  exact ha _ fix

end JSP1045
#print axioms JSP1045.four_neighborhood
#print axioms JSP1045.four_of_factor
