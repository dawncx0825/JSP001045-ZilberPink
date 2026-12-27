import OAI.NumberTheory.Transcendence.Groups.Group.Equations
import OAI.AlgebraicGeometry.ZilberPink.Pink.RationalLie
import OAI.NumberTheory.Transcendence.Groups.Structure.Levi
import OAI.NumberTheory.Transcendence.Groups.Tangent.Vector

/-! Rational polynomial coordinates on a unipotent group via the nilpotent
logarithm and a rational basis of its matrix Lie algebra. -/
noncomputable section
namespace JSP1045.Adelic
open Set Matrix OAI.AlgebraicGeometry.ZilberPink.Pink
open OAI.NumberTheory.Transcendence Groups
open MvPolynomial (aeval)
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] LieTheory.assemblyStep

private theorem lie_coordinates (G : QGrp) :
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

theorem unip_chart (G : QGrp) (hu : Unipotent G.sub) :
    ∃ (ι : Type) (_ : Fintype ι)
      (p : ι → MvPolynomial (Bool × G.n × G.n) ℚ)
      (r : (Bool × G.n × G.n) → MvPolynomial ι ℚ),
      (∀ x : G, ∀ j, aeval (fun i => aeval (glEntries x.val) (p i)) (r j) =
        glEntries x.val j) ∧
      (∀ t : ι → ℂ, ∃ y : G, ∀ j, aeval t (r j) = glEntries y.val j) := by
  obtain ⟨ι,_,b,hb⟩ := lie_coordinates G
  let L := G.closed.lieMore.logEquiv hu
  let c : G → ι → ℂ := fun x => b.equivFun (L x)
  let d : (ι → ℂ) → G := fun t => L.symm (b.equivFun.symm t)
  have gal (σ : GalC) (t : ι → ℂ) :
      G.lieGal σ (b.equivFun.symm t) = b.equivFun.symm (twist σ t) := by
    rw [b.equivFun_symm_apply,b.equivFun_symm_apply,map_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [map_smulₛₗ, show G.lieGal σ (b i) = b i from Subtype.ext (hb i σ (.rat _))]
      rfl
  have regL : VRegular L :=
    (vRegular_submodule (P := G.lie.toSubmodule)).mpr
      (G.closed.lieMore.regular_logEquiv hu).subtype_val.vMatrix
  have regc : Regular c := vRegular_pi_complex.mp (regL.map b.equivFun.toLinearMap)
  have ratc : RationalOn ℚ (s := (G.sub : Set (GL G.n ℂ))) c := by
    intro σ hs x hx hx'
    apply b.equivFun.symm.injective
    rw [← gal]
    simp only [c,LinearEquiv.symm_apply_apply]
    exact Subtype.ext (twist_nilLog σ x)
  choose p hp using fun i => (regular_rationalOn_GL_iff G.rational).mp
    ⟨regular_pi_iff.mp regc i,rationalOn_pi_iff.mp ratc i⟩
  have regb : Regular b.equivFun.symm := by
    apply regular_subtype_iff.mpr
    apply vRegular_matrix.mp
    exact vRegular_submodule.mp
      ((regular_id (X := ι → ℂ)).vPi.map b.equivFun.symm.toLinearMap)
  have regd : Regular fun t => glEntries (d t).val :=
    regular_glEntries.comp ((G.closed.lieMore.regular_logEquiv_symm hu).comp regb).subtype_val
  have ratd : EquivariantOver ℚ (fun t => glEntries (d t).val) := by
    intro σ hs t
    rw [twist_glEntries]
    apply congrArg glEntries
    change twist σ (nilExp (b.equivFun.symm t).val) = nilExp (b.equivFun.symm (twist σ t)).val
    rw [twist_nilExp, ← gal]
    rfl
  choose r hr using fun j => (zInducing_id.regular_equivariantOver_iff
    (equivariantOver_id (K := ℚ) (X := ι → ℂ))).mp
      ⟨regular_pi_iff.mp regd j,equivariantOver_pi_iff.mp ratd j⟩
  refine ⟨ι, inferInstance,p,r,fun x j => ?_,fun t => ⟨d t, fun j => hr j t⟩⟩
  have e : (fun i => aeval (glEntries x.val) (p i)) = c x := funext fun i => hp i x
  rw [e, show aeval (c x) (r j) = _ from hr j (c x)]
  simp only [c,d,LinearEquiv.symm_apply_apply,Equiv.symm_apply_apply]

end JSP1045.Adelic
#print axioms JSP1045.Adelic.unip_chart
