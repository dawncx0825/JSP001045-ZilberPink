module
public import JSP1045.AffineNorm
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-
SPDX-License-Identifier: Apache-2.0
The normalization and cover setup adapts OpenAI/math (OpenAI and
contributors), https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Geo/An/SolDense.lean
-/

/-! Inverse growth for a single-valued nonvanishing holomorphic
function on any irreducible affine variety in characteristic zero. -/
@[expose] public noncomputable section
namespace JSP1045.AffineUnit
open _root_.Topology Filter Set Function
open OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.ZilberPink.Coefficients

variable {k A : Type} [Field k] [CommRing A] [Algebra k A] {σ : k →+* ℂ}

private lemma on_cover {ι B : Type} [Finite ι] [CommRing B] [IsDomain B] [Algebra k B]
    [Algebra (MvPolynomial ι k) B] [IsScalarTower k (MvPolynomial ι k) B]
    [Algebra.IsIntegral (MvPolynomial ι k) B]
    [Finite (B ≃ₐ[MvPolynomial ι k] B)]
    [Algebra.IsInvariant (MvPolynomial ι k) B (B ≃ₐ[MvPolynomial ι k] B)]
    (hinj : Injective (algebraMap (MvPolynomial ι k) B))
    {F : Sol σ B → ℂ} (c : Continuous F) (nz : ∀ x, F x ≠ 0)
    (hol : AlongArcs F) (bound : Controlled F) : Controlled (fun x => (F x)⁻¹) := by
  let R := MvPolynomial ι k
  let := Fintype.ofFinite (B ≃ₐ[R] B)
  have hint : Algebra.IsIntegral R B := inferInstance
  have hq : IsQuotientMap (res R (σ := σ) (B := B)) :=
    (Sol.proper_comp σ (IsScalarTower.toAlgHom k R B) hint.1).isClosedMap.isQuotientMap
      (Sol.continuous_comp _) (Sol.surj_comp_integral σ (IsScalarTower.toAlgHom k R B)
        hint.1 hinj)
  obtain ⟨N,cn,e⟩ := norm_descend hq c
  have nn (y) : N y ≠ 0 := by
    obtain ⟨x,rfl⟩ := hq.surjective y
    exact fun h => prod_nz (R := R) nz x ((congrFun e x).symm.trans h)
  have an : AlongArcs (N ∘ res R (B := B)) := e.symm ▸ prod_arcs hol
  have bn : Controlled (N ∘ res R (B := B)) := e.symm ▸ prod_bound bound
  obtain ⟨a,ha⟩ := norm_const hq cn nn an bn
  exact fun {_} b x h => inv_of_prod (R := R) nz bound (a := a) (fun y => (congrFun e y).symm.trans (ha _)) b x h

variable [Algebra.FiniteType k A] [IsDomain A]

theorem inverse {F : Sol σ A → ℂ} (c : Continuous F) (nz : ∀ x, F x ≠ 0)
    (hol : AlongArcs F) (bound : Controlled F) : Controlled (fun x => (F x)⁻¹) := by
  have : CharZero k := by let := σ.toAlgebra; exact CharZero.of_module ℂ
  obtain ⟨n,g,hg,hi⟩ := exists_integral_inj_algHom_of_fg k A
  let R := MvPolynomial (Fin n) k
  let := g.toRingHom.toAlgebra
  have : Algebra.IsIntegral R A := ⟨hi⟩
  have : IsScalarTower k R A := .of_algebraMap_eq (fun _ => (g.commutes _).symm)
  have := Algebra.FiniteType.of_restrictScalars_finiteType k R A
  obtain ⟨B,_,_,i,_,hint,hinj,_,_,inj,integ⟩ := hasInvariantCover R A hg
  let := Algebra.compHom B (algebraMap k R)
  have : IsScalarTower k R B := .of_algebraMap_eq (fun _ => rfl)
  let j := i.restrictScalars k
  let π : Sol σ B → Sol σ A := fun x => x.comp j
  have cp : Continuous π := Sol.continuous_comp j
  have hp : AlongArcs (F ∘ π) := fun x z cx hx =>
    hol (π ∘ x) z (cp.continuousAt.comp cx) (fun a => hx (j a))
  have bp : Controlled (F ∘ π) := fun b x hx => bound b (π ∘ x) (fun a => hx (j a))
  have inv : Controlled (fun y => (F (π y))⁻¹) := fun b x h =>
    on_cover hinj (c.comp cp) (fun _ => nz _) hp bp b x h
  intro T b x hx
  choose y hy using fun t => Sol.surj_comp_integral σ j integ inj (x t)
  have br (r : R) : b.Bound (fun t => y t (algebraMap R B r)) := by
    refine (hx (algebraMap R A r)).congr fun t => ?_
    exact (DFunLike.congr_fun (hy t).symm (algebraMap R A r)).trans
      (congrArg (y t) (i.commutes r))
  exact (inv b y (lift_bound b y br)).congr fun t => congrArg (fun a => (F a)⁻¹) (hy t)

end JSP1045.AffineUnit
#print axioms JSP1045.AffineUnit.inverse
