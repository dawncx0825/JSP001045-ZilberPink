import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.RootSpecialization
import JSP1045.SpreadDimension
import OAI.NumberTheory.Transcendence.Shared.FieldJet
import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.RootTangents

/-! Infinitesimal lifts from a transcendence basis. -/
noncomputable section
namespace JSP1045
open Set Module Filter Topology TrivSqZeroExt MvPolynomial
open scoped DualNumber
open OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.AG
open OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

variable {I J : Type} [Fintype I] [Fintype J] {t : I → ℂ}

omit [Fintype I] in
theorem jet_exists (h : AlgebraicIndependent ℤ t) (v : I → ℂ) :
    ∃ f : ℂ →+* ℂ[ε], (∀ a, (f a).fst = a) ∧ ∀ i, (f (t i)).snd = v i := by
  let w : I → ℂ[ε] := fun i => ⟨t i,v i⟩
  let q := (aeval w : MvPolynomial I ℤ →ₐ[ℤ] ℂ[ε])
  have e : (fstHom ℤ ℂ ℂ).comp q = aeval t := by
    ext i
    change ((aeval w) (X i : MvPolynomial I ℤ)).fst = (aeval t) (X i : MvPolynomial I ℤ)
    rw [aeval_X,aeval_X]; rfl
  obtain ⟨f,hf,eq⟩ := FieldJet.exists_section (aeval t : MvPolynomial I ℤ →ₐ[ℤ] ℂ).toRingHom h q.toRingHom
    (fun a => DFunLike.congr_fun e a)
  refine ⟨f,hf,fun i => ?_⟩
  have eqi : f (t i) = w i := by
    have hi := eq (X i)
    change f (aeval t (X i : MvPolynomial I ℤ)) = aeval w (X i : MvPolynomial I ℤ) at hi
    rwa [aeval_X,aeval_X] at hi
  rw [eqi]; rfl

theorem jet_polynomial {f : ℂ →+* ℂ[ε]} (hf : ∀ a, (f a).fst = a)
    (x : J → ℂ) (p : MvPolynomial J ℤ) :
    fderiv ℂ (fun y => aeval y p) x (fun i => (f (x i)).snd) = (f (aeval x p)).snd := by
  rw [df]
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add,add_mul,Finset.sum_add_distrib,hp,hq,snd_add]
  | mul_X p j hp =>
    simp only [Derivation.leibniz,smul_eq_mul,map_add,map_mul,aeval_X,
      add_mul,Finset.sum_add_distrib,snd_mul,hf,mul_assoc,← Finset.mul_sum,hp]
    classical
    simp [pderiv_X,Pi.single_apply,apply_ite,mul_comm]

-- The last step is the integer-valued test from OpenAI/math
-- ReturnEstimates/Replace.lean, param_poly (Apache-2.0).
theorem GenericPoint.independent (g : GenericPoint univ t) : AlgebraicIndependent ℤ t := by
  change Function.Injective (aeval t : MvPolynomial I ℤ →ₐ[ℤ] ℂ)
  apply (injective_iff_map_eq_zero _).mpr
  intro p hp
  have d := defined_singleton.mpr (show QPt (0 : ℂ) by intro; simp)
  have h : (univ : Set (I → ℂ)) ⊆ {x | aeval x p = 0} :=
    g.2 _ (zc_singleton.preimage (Morph.aeval Morph.id.apply p))
      (d.preimage (QMorph.aeval_int QMorph.id.apply p)) hp
  refine MvPolynomial.funext fun a => ?_
  rw [map_zero]
  apply (Int.cast_injective (α := ℂ))
  rw [Int.cast_zero]
  exact (PeriodBounds.ReturnBounds.map_int_aeval (algebraMap ℤ ℂ) a p).trans (h trivial)

theorem stem_surj {r : Root J} {x : J → ℂ} {g : (r.σ → ℂ) → J → ℂ}
    (s : r.Stem x g) (b : (J → ℂ) →L[ℂ] (I → ℂ)) (ι : I → J)
    (proj : ∀ y i, b y i = y (ι i)) (gt : GenericPoint univ (b x)) :
    Function.Surjective (fderiv ℂ (b ∘ g) (r.param x)) := by
  rw [fderiv_comp _ b.differentiableAt s.analytic.differentiableAt,b.fderiv]
  intro v
  obtain ⟨f,hf,df⟩ := jet_exists gt.independent v
  let u (i) := (f (x i)).snd
  have h : u ∈ r.tan x := by
    apply (r.mem_tan).mpr
    intro i
    rw [jet_polynomial hf x (r.raw i),(r.mem_base.mp s.base_mem).1 i,map_zero]
    rfl
  refine ⟨r.param u,?_⟩
  rw [ContinuousLinearMap.comp_apply,s.fderiv_param h]
  funext i
  rw [proj]
  exact (congrArg (fun z => (f z).snd) (proj x i).symm).trans (df i)

end JSP1045
