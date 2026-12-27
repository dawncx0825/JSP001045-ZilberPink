import JSP1045.PinkGrowthReal
import OAI.NumberTheory.Transcendence.Groups.Tangent.Vector
import OAI.NumberTheory.Transcendence.Groups.Arith.Bounded
import Mathlib.LinearAlgebra.Basis.SMul

/-! A rational basis of the adjoint representation with integral structure constants.
The first coordinate lemma is shared with the unipotent chart argument. -/
noncomputable section
namespace JSP1045.PinkGrowth
open Set Matrix OAI.AlgebraicGeometry.ZilberPink.Pink
open OAI.NumberTheory.Transcendence Groups Module
attribute [local instance 100] LieRing.ofAssociativeRing
theorem rational_coordinates (G : QGrp) :
    ∃ (ι : Type) (_ : Fintype ι) (b : Module.Basis ι ℂ G.lie),
      ∀ i, IsRationalPoint ℚ (b i).val := by
  classical
  let S := G.lie.toSubmodule
  let U : Set S := {x | IsRationalPoint ℚ x.val}
  have sp : Submodule.span ℂ U = ⊤ := by
    apply Submodule.map_injective_of_injective S.subtype_injective
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype]
    have e : S.subtype '' U = {v | v ∈ S ∧ IsRationalPoint ℚ v} :=
      Set.ext fun _ => ⟨fun ⟨x,hx,eq⟩ => eq ▸ ⟨x.property,hx⟩,
        fun ⟨hv,hr⟩ => ⟨⟨_,hv⟩,hr,rfl⟩⟩
    rw [e]
    exact DefinedOver.span_rat_matrix (U := S) G.rational.lieOf
  obtain ⟨b,hb,hsp,li⟩ := exists_linearIndependent ℂ U
  have gen : ⊤ ≤ Submodule.span ℂ (Set.range ((↑) : b → S)) := by
    rw [Subtype.range_val, hsp, sp]
  let B : Module.Basis b ℂ S := Module.Basis.mk li gen
  have := Module.Finite.finite_basis B
  refine ⟨b,Fintype.ofFinite b,B,fun i => ?_⟩
  have e : B i = i.val := Module.Basis.mk_apply _ _ _
  change IsRationalPoint ℚ (B i).val
  rw [e]
  exact hb i.property

variable {G : QGrp} {ι : Type} [Fintype ι]

def RatBasis (b : Basis ι ℂ G.lie) := ∀ σ i, G.lieGal σ (b i) = b i

lemma RatBasis.twist {b : Basis ι ℂ G.lie} (r : RatBasis b) (σ : GalC) (t : ι → ℂ) :
    G.lieGal σ (b.equivFun.symm t) = b.equivFun.symm (Groups.twist σ t) := by
  rw [b.equivFun_symm_apply,b.equivFun_symm_apply,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smulₛₗ,r σ]; rfl

lemma RatBasis.coord {b : Basis ι ℂ G.lie} (r : RatBasis b) (σ : GalC) (v : G.lie) :
    b.equivFun (G.lieGal σ v) = Groups.twist σ (b.equivFun v) := by
  apply b.equivFun.symm.injective
  rw [← r.twist,b.equivFun.symm_apply_apply,b.equivFun.symm_apply_apply]

lemma RatBasis.real {b : Basis ι ℂ G.lie} (r : RatBasis b) :
    ∃ e : Basis ι ℝ (RealLie G), (∀ v i, (e.equivFun v i : ℂ) = b.equivFun v.val i) ∧
      (∀ i, (e i).val = b i) := by
  classical
  let p : RealLie G →ₗ[ℝ] (ι → ℝ) := {
    toFun := fun v i => (b.equivFun v.val i).re
    map_add' := by intros; ext i; simp
    map_smul' := by
      intro t v
      ext i
      change (b.equivFun (t • v.val) i).re = t * (b.equivFun v.val i).re
      rw [← Complex.coe_smul,map_smul,Pi.smul_apply,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] }
  have co (v : RealLie G) (i : ι) : (p v i : ℂ) = b.equivFun v.val i := by
    apply Complex.conj_eq_iff_re.mp
    exact congrFun ((r.coord cc v.val).symm.trans (congrArg b.equivFun
      (show G.lieCc v.val = v.val from v.property))) i
  have inj : Function.Injective p := by
    intro v w h
    exact Subtype.ext (b.equivFun.injective (funext fun i => by rw [← co,← co,h]))
  have sur : Function.Surjective p := by
    intro t
    let z : ι → ℂ := fun i => t i
    have h : G.lieCc (b.equivFun.symm z) = b.equivFun.symm z :=
      (r.twist cc z).trans (congrArg _ (funext fun i => Complex.conj_ofReal (t i)))
    refine ⟨⟨_,h⟩,funext fun i => Complex.ofReal_injective ?_⟩
    rw [co]
    exact congrFun (b.equivFun.apply_symm_apply z) i
  let e := Basis.ofEquivFun (LinearEquiv.ofBijective p ⟨inj,sur⟩)
  have ep (v) (i) : (e.equivFun v i : ℂ) = b.equivFun v.val i := by
    unfold e
    rw [Basis.equivFun_ofEquivFun]
    exact co v i
  refine ⟨e,ep,fun i => b.equivFun.injective (funext fun j => ?_)⟩
  rw [← ep]
  simp [apply_ite]

lemma RatBasis.bracket {b : Basis ι ℂ G.lie} (r : RatBasis b) (i j k : ι) :
    IsRationalPoint ℚ (b.equivFun ⁅b i,b j⁆ k) := by
  intro σ _
  have a : G.lieGal σ ⁅b i,b j⁆ = ⁅b i,b j⁆ := by
    apply Subtype.ext
    change Groups.twist σ ((b i).val * (b j).val - (b j).val * (b i).val) =
      (b i).val * (b j).val - (b j).val * (b i).val
    have e (l) : Groups.twist σ (b l).val = (b l).val := congrArg Subtype.val (r σ l)
    rw [twist_sub,twist_matrix_mul,twist_matrix_mul,e,e]
  exact congrFun ((r.coord σ _).symm.trans (congrArg b.equivFun a)) k

end JSP1045.PinkGrowth
#print axioms JSP1045.PinkGrowth.RatBasis.real
#print axioms JSP1045.PinkGrowth.RatBasis.bracket
