/-
SPDX-License-Identifier: Apache-2.0
The passage from a DeltaPool to a CurveInduction is adapted from OpenAI/math,
OpenAI and contributors, Jacobi/Deformation/Interior.lean at
https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Jacobi/Deformation/Interior.lean
We vary a single free system of branch parameters over the fixed base.
-/
import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Deformation.Thickening
import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Affine.Connectedness
import OAI.AlgebraicGeometry.ZilberPink.Jacobi.InductionCriterion
import OAI.AlgebraicGeometry.ZilberPink.AG.SmoothPt

noncomputable section
namespace JSP1045.Prym
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink AG Jacobi Transport Analytic

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {S : AffineChart E} {κ : Type} [Finite κ] (ι : Type) [Finite ι]

/-- An independent time and affine linear system, over an étale chart. -/
structure FreeBase (S : AffineChart E) (α : Type) [Finite α] extends CurveInduction S.H where
  k : α → Y.A
  independent : Set.InjOn (fun p : Y.Pt => ((x.pt p,p t),p ∘ k)) {p | p t ≠ 0}
  dim : ∀ p : (S.Pt × ℂ) × (α → ℂ), HasDim p (Nat.card (Option ι))

theorem freeBase {y : κ → S.A} (c : Charted E y) : Nonempty (FreeBase S ι) := by
  obtain ⟨P,u⟩ := c.pool ι
  let Z := (S.Pt × ℂ) × (ι → ℂ)
  have : _root_.AlgebraicGeometry.Smooth (model Z).π :=
    smooth_prod (smooth_prod inferInstance smooth_complex) (smooth_pi fun _ => smooth_complex)
  have dim (p : Z) : HasDim p (Nat.card (Option (κ ⊕ ι))) := by
    let := Fintype.ofFinite ι
    let := Fintype.ofFinite κ
    simpa [Nat.card_eq_fintype_card,add_right_comm _ 1] using
      ((c.dim p.1.1).prod (pureDim_model ℂ p.1.2)).prod (pureDim_model (ι → ℂ) p.2)
  let X := Sol (algebraMap E ℂ) P.A
  let k : ι → P.A := P.ξ ∘ Sum.inr
  let f : X → Z := fun p => ((p.comp P.x,p P.t),p ∘ k)
  have m (T : Type) [Var T] (p : T → X)
      (a : ∀ r, Morph (fun t => p t r)) : Morph (f ∘ p) :=
    ((into_hall S.H (fun _ => a _)).prodMk (a _)).prodMk
      (morph_pi_iff.mpr fun _ => a _)
  have i : Set.InjOn f {p | p P.t ≠ 0} := by
    intro p hp q _ e
    obtain ⟨⟨x,t⟩,v⟩ := (Prod.mk.inj e).imp Prod.mk.inj id
    exact Sol.equivAlgHom.injective (u _ _ ⟨DFunLike.congr_fun x,t,hp⟩ (congrFun v))
  obtain ⟨j,_⟩ := P.reach 1 one_ne_zero
  have conn := P.chart.connect none (S.a.comp j) dim f m i
  have := P.chart.smooth
  let Y := house P.A conn
  have ne : P.t ≠ 0 := by
    obtain ⟨p,hp⟩ := (P.chart.dense none).nonempty
    exact fun h => hp ((congrArg p h).trans (map_zero p))
  obtain ⟨a⟩ := AffineChart.away (X := Y) ne
  refine ⟨⟨⟨Y,AffineChart.hom P.x,_,P.ξ,P.t,P.chart,?_,a⟩,k,i,dim⟩⟩
  intro g ng
  obtain ⟨d,x,t,n⟩ := P.reach g ng
  exact ⟨AffineChart.hom d, Hom.ext (RingHom.ext x),t,n⟩

end JSP1045.Prym
#print axioms JSP1045.Prym.freeBase
