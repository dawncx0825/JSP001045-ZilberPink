import JSP1045.LevelPass
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.PrescribedPoints
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.EtaleMap

/-! A pointed finite étale cover of a smooth geometrically integral
affine on which any given dyadic system has level four. -/
noncomputable section
namespace JSP1045

open AlgebraicGeometry
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open OAI.AlgebraicGeometry.ZilberPink.Period

variable {H : Hall} {n : Type} [Fintype n] [DecidableEq n]

/-- A chosen sheet through a point is contained in a geometrically integral
finite étale refinement, allowing an extension of the constant field. -/
theorem finite_pass {s : H.Mark} {A : Type} [CommRing A] [Algebra H.A A]
    [Algebra.Etale H.A A] [Module.Finite H.A A] (a : Sol (H.loc s).toRingHom A) :
    ∃ (J : Hall) (f : Pass J H) (g : A →+* J.A), f.ψ.Etale ∧ f.ψ.Finite ∧ f.lift J.zero = s ∧
      g.comp (algebraMap H.A A) = f.ψ ∧ J.a.toRingHom.comp g = a.toRingHom := by
  let := Algebra.compHom A (algebraMap H.E H.A)
  have : IsScalarTower H.E H.A A := .of_algebraMap_eq' rfl
  have : Algebra.Smooth H.E A := .comp H.E H.A A
  let x : A →ₐ[H.E] ℂ := ⟨a.toRingHom,fun c => (a.commutes _).trans ((H.loc s).commutes c)⟩
  obtain ⟨J,g,hg,ha⟩ := hall_of_smooth x
  change J.a.toRingHom.comp g = a.toRingHom at ha
  have e : J.a.toRingHom.comp (g.comp (algebraMap H.A A)) = (H.loc s).toRingHom := by
    rw [← RingHom.comp_assoc,ha]
    exact RingHom.ext (fun r => a.commutes r)
  obtain ⟨b,eb,hb⟩ := hom_of_point (H.loc s) J.a _ e
  obtain ⟨f,rfl,he⟩ := b.through J.zero s (by rw [J.loc_zero,hb])
  refine ⟨J,f,g,?_,?_,he,eb.symm,ha⟩
  · rw [eb]
    exact etale_comp (RingHom.etale_algebraMap.mpr inferInstance) hg.etale
  · rw [eb]
    exact (RingHom.Finite.of_surjective _ hg.surj).comp
      (RingHom.finite_algebraMap.mpr inferInstance)

/-- This finite étale base change preserves the entire marking space
up to surjection, with a prescribed marking over the new anchor. -/
theorem level_cover (V : ArithmeticSystem 2 H n) (s : H.Mark) :
    ∃ (J : Hall) (f : Pass J H), f.ψ.Etale ∧ f.ψ.Finite ∧ f.lift J.zero = s ∧
      Function.Surjective f.lift ∧ LevelFour (V.pull f) := by
  obtain ⟨A,_,_,_,_,a,ha⟩ := four_neighborhood V s
  obtain ⟨J,f,g,et,fin,lift,hg,eq⟩ := finite_pass a
  exact ⟨J,f,et,fin,lift,f.onto et fin,four_of_factor V ha f lift g hg eq⟩

end JSP1045
#print axioms JSP1045.level_cover
