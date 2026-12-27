import JSP1045.PrymDivSquare
import OAI.NumberTheory.Transcendence.Geo.Scheme.FlatRank
import Mathlib.Algebra.QuadraticAlgebra.Basic

/-! On an affine trivialization the cover is the spectrum of a
quadratic algebra, free on the basis (1,ω). -/
noncomputable section
set_option maxHeartbeats 65000
namespace JSP1045.Prym.Quad
open AlgebraicGeometry CategoryTheory Limits
open OAI.NumberTheory.Transcendence QuadraticAlgebra

variable {R : Type} [CommRing R] (a : R)

abbrev Ring := QuadraticAlgebra R a 0
abbrev alg : R →+* Ring a := algebraMap R _
abbrev pi : Sp (Ring a) ⟶ Sp R := Sp.map (alg a)
abbrev root : (Sp (Ring a)).Raw := Sp.raw (ω : Ring a)

lemma pi_coord (r : R) : (pi a).spCoord r = Sp.raw (alg a r) := by
  have := Scheme.Hom.spCoord_comp_map (𝟙 (Sp (Ring a))) (alg a) r
  simpa [Scheme.Hom.spCoord_def] using this

lemma lift_ring {B : Type} [CommRing B] (f : R →+* B) (b : B) (hb : b ^ 2 = f a) :
    ∃ g : Ring a →+* B, ∀ c, g c = f c.re + f c.im * b := by
  let := f.toAlgebra
  have h : b * b = a • (1 : B) + (0 : R) • b := by
    rw [← sq,hb,zero_smul,add_zero,Algebra.smul_def,mul_one]
    rfl
  refine ⟨(QuadraticAlgebra.lift ⟨b,h⟩).toRingHom,fun c => ?_⟩
  change c.re • (1 : B) + c.im • b = _
  rw [Algebra.smul_def,Algebra.smul_def,mul_one]
  rfl

theorem universal : RootUniversal 1 (Sp.raw a) (pi a) (root a) := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · rw [map_one]
    exact fun x => (Sp.regAt_raw _ x).line
  · change (Sp.raw (ω : Ring a)) ^ 2 = (pi a).spCoord a
    rw [pi_coord,← map_pow,sq,omega_mul_omega_eq_algebraMap,map_zero,zero_mul,add_zero]
  · intro Z q z hz
    have reg := hz.reg
    rw [map_one] at reg
    obtain ⟨g,hg⟩ := lift_ring a q.spCoord z hz.sq
    obtain ⟨m,hm⟩ := Scheme.Hom.exists_spCoord g fun c => by
      rw [hg]
      exact fun x _ => (q.regAt_spCoord _ _).add ((q.regAt_spCoord _ _).mul (reg x).scheme)
    refine ⟨m,Scheme.Hom.ext_spCoord _ _ (fun r => ?_),?_⟩
    · rw [Scheme.Hom.spCoord_comp_map,hm,hg]
      simp [alg]
    · change m.spCoord (ω : Ring a) = z
      rw [hm,hg]
      simp
  · intro Z f g he hy
    have h (r : R) : f.spCoord (alg a r) = g.spCoord (alg a r) := by
      rw [← Scheme.Hom.spCoord_comp_map,← Scheme.Hom.spCoord_comp_map]
      exact congrArg (fun p => Scheme.Hom.spCoord p r) he
    change f.spCoord (ω : Ring a) = g.spCoord (ω : Ring a) at hy
    apply Scheme.Hom.ext_spCoord
    intro c
    rw [← re_smul_add_im_smul c,Algebra.smul_def,Algebra.smul_def,mul_one]
    simp only [map_add,map_mul,h,hy]

instance pi_finite : IsFinite (pi a) := by
  apply (IsFinite.SpecMap_iff _).mpr
  simp [alg,RingHom.finite_algebraMap]
  infer_instance

instance pi_flat : Flat (pi a) := by
  apply Flat.SpecMap_iff.mpr
  simp [alg,RingHom.flat_algebraMap_iff]
  infer_instance

lemma pi_rank (x : Sp R) : (pi a).finrank x = 2 := by
  have : Nontrivial R := PrimeSpectrum.nontrivial x
  refine (Scheme.Hom.finrank_SpecMap_algebraMap R (Ring a) x).trans ?_
  rw [Module.rankAtStalk_eq_finrank_of_free]
  change Module.finrank R (Ring a) = 2
  rw [Module.finrank_eq_card_basis (QuadraticAlgebra.basis a 0)]
  simp

end JSP1045.Prym.Quad
#print axioms JSP1045.Prym.Quad.universal
