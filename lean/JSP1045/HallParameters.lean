import JSP1045.HallModel
import Mathlib.RingTheory.NoetherNormalization

/-! Noether normalization selects independent parameters and a finite
set of branches of the coefficient tuple at the anchoring point. -/
noncomputable section
namespace JSP1045.HallTile
open Set MvPolynomial OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Groups
open PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.AG

theorem generic_of_independent {I : Type} [Finite I] {t : I → ℂ}
    (h : AlgebraicIndependent ℚ t) : GenericPoint univ t := by
  have inj : Function.Injective (aeval t : MvPolynomial I qbar →ₐ[qbar] ℂ) :=
    h.extendScalars qbar
  refine ⟨trivial,?_⟩
  intro S c d ht x _
  by_contra n
  obtain ⟨p,ne,z⟩ := Imm.id.sep_poly_q QMorph.id c d n
  have e : p = 0 := inj ((z t ht).trans (map_zero _).symm)
  exact ne (e ▸ map_zero _)

variable {H : Hall}
abbrev evalPt (s : H.Pt) : H.A →ₐ[H.E] ℂ :=
  { s.toRingHom with commutes' := s.commutes }

theorem parameters (inj : Function.Injective H.a.toRingHom) :
    ∃ (I : FI) (b : I → H.A),
      GenericPoint univ (fun i => H.a (b i)) ∧
      {s : H.Pt | ∀ k, s (b k) = H.a (b k)}.Finite := by
  obtain ⟨n,g,hg,hi⟩ := exists_integral_inj_algHom_of_fg H.E H.A
  let R := MvPolynomial (Fin n) H.E
  let b := fun k => g (X k)
  let t := fun k => H.a (b k)
  have e : (aeval t : R →ₐ[H.E] ℂ) = (evalPt H.a).comp g := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [aeval_X]
    rfl
  have ind : AlgebraicIndependent H.E t := by
    change Function.Injective (aeval t : R →ₐ[H.E] ℂ)
    rw [e]
    exact inj.comp hg
  refine ⟨FI.of (Fin n),b,generic_of_independent (ind.restrictScalars (algebraMap ℚ H.E).injective),?_⟩
  let := g.toRingHom.toAlgebra
  have : Algebra.IsIntegral R H.A := ⟨hi⟩
  have : IsScalarTower H.E R H.A := .of_algebraMap_eq (fun _ => (g.commutes _).symm)
  have := Algebra.FiniteType.of_restrictScalars_finiteType H.E R H.A
  have : Module.Finite R H.A := Algebra.IsIntegral.finite
  let T := {s : H.Pt | ∀ k, s (b k) = H.a (b k)}
  let := ((evalPt H.a).comp g).toRingHom.toAlgebra
  have same (s : T) : (evalPt s.val).comp g = (evalPt H.a).comp g :=
    MvPolynomial.algHom_ext s.prop
  let embed : T → (H.A →ₐ[R] ℂ) := fun s =>
    { s.val.toRingHom with commutes' := fun r => DFunLike.congr_fun (same s) r }
  apply finite_coe_iff.mp
  apply Finite.of_injective embed
  exact fun _ _ eq => Subtype.ext (Sol.ext fun r => DFunLike.congr_fun eq r)

end JSP1045.HallTile
