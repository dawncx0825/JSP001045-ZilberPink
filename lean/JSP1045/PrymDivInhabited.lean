/-
SPDX-License-Identifier: Apache-2.0
The smoothness of the last coordinate is adapted from OpenAI/math,
OpenAI and contributors, Jacobi/Deformation/Diagram.lean at
https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Jacobi/Deformation/Diagram.lean
Here the coordinate belongs to an arbitrary induction chart.
-/
import JSP1045.PrymAnchor
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.PolylogGrowth
import OAI.AlgebraicGeometry.ZilberPink.Transport.BoundaryRays
import Mathlib.RingTheory.PolynomialAlgebra

/-! The source of a comparison cannot be empty when the target has
positive rank. We construct one transverse ray on the induction chart. -/
noncomputable section
namespace JSP1045.Prym
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems Analytic
open OAI.AlgebraicGeometry.ZilberPink FlagGeneration.CurveDetection
open Jacobi Transport Coefficients Tangent Filter _root_.Topology

section
attribute [local instance] Polynomial.algebra
open Polynomial in
private lemma smooth_time {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι : Type} [Finite ι] {W : AffineChart E} {y : Option ι → W.A}
    (c : Charted E y) :
    (eval₂RingHom (algebraMap ℚ W.A) (y none)).Smooth := by
  have : Algebra.FormallyEtale ℚ E := .of_isSeparable ..
  have : Algebra.FinitePresentation ℚ E :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have : Algebra.Etale ℚ E := .mk
  let M := MvPolynomial ι E
  have : Algebra.Smooth E M := .mk
  let f := algebraMap ℚ[X] M[X]
  have sf := RingHom.Smooth.isStableUnderBaseChange ℚ M ℚ[X] M[X]
    (RingHom.smooth_algebraMap.mpr (.comp ℚ E M))
  let g := (MvPolynomial.optionEquivLeft E ι).symm
  have sg := RingHom.Smooth.of_bijective
    (R := M[X]) (S := MvPolynomial (Option ι) E)
    (f := g.toAlgHom.toRingHom) g.bijective
  let h := (MvPolynomial.aeval (R := E) y).toRingHom
  have sh : h.Smooth := by
    let := h.toAlgebra
    have : Algebra.Etale (MvPolynomial (Option ι) E) W.A := c
    exact inferInstanceAs (Algebra.Smooth _ _)
  suffices eval₂RingHom (algebraMap ℚ W.A) (y none) =
      h.comp (g.toAlgHom.toRingHom.comp f) by
    rw [this]; exact (sf.comp sg).comp sh
  apply ringHom_ext' (Subsingleton.elim ..)
  rw [coe_eval₂RingHom, eval₂_X]
  have gx : g X = MvPolynomial.X none :=
    (g.symm_apply_eq.mp (MvPolynomial.optionEquivLeft_X_none ..)).symm
  change y none = h (g (X.map (algebraMap ℚ M)))
  rw [map_X,gx]
  exact (MvPolynomial.aeval_X ..).symm

end

variable {S : Hall} (b : CurveInduction S) (j : Hom S b.Y.H) (hj : j.ψ b.t = 0)

private def coast (hj : j.ψ b.t = 0) : Coast S b.star.U.H :=
  ⟨b.Y.H,j,b.star.loc,b.t,smooth_time (W := b.Y) b.chart,hj,b.star.inlet.away⟩

private theorem wave_exists (x : S.Pt) : Nonempty ((coast b j hj).Wave x) := by
  let y := j.pt x
  let c := splice b.ξ b.t
  let p := y ∘ b.ξ
  let u := fun z : ℂ => splice p (Puiseux.q z)
  have cu : Continuous u := continuous_splice continuous_const Puiseux.continuous_q
  have t0 : y b.t = 0 := (congrArg x hj).trans (map_zero _)
  have tu : Tendsto u high (𝓝 (y ∘ c)) := by
    have h : y ∘ c = splice p 0 := by
      funext i
      cases i
      · exact t0
      · rfl
    rw [h]
    have tq : Tendsto Puiseux.q high (𝓝 0) := by
      have e : Puiseux.q = Coefficients.q := funext fun z => (q_eq_exp z).symm
      rw [e]
      exact tendsto_q.mono_right nhdsWithin_le_nhds
    exact (continuous_splice (b := fun _ : ℂ => p) continuous_const continuous_id).continuousAt.tendsto.comp tq
  obtain ⟨F,hF,left,right⟩ := (b.chart.iso y).exists_inverse
  let g := Function.invFun b.star.loc.pt ∘ F ∘ u
  have eq : F ∘ u =ᶠ[high] b.star.loc.pt ∘ g := by
    filter_upwards [right.comp_tendsto tu] with z hz
    refine (Function.invFun_eq ?_).symm
    change F (u z) ∈ Set.range b.star.loc.pt
    rw [b.star.range_pt]
    exact (congrFun hz none).trans_ne (Puiseux.q_ne z)
  have cg : ∀ᶠ z in high, ContinuousAt g z := by
    filter_upwards [tu.eventually hF.eventually,high_nhds eq] with z hz he
    exact b.star.openImm.isOpenEmbedding.isEmbedding.continuousAt_iff.mpr
      ((hz.continuousAt.comp cu.continuousAt).congr he)
  obtain ⟨a,ca,la⟩ := high_lift (H := b.star.U.H) cg
  let C := coast b j hj
  have lift : F ∘ u =ᶠ[high] (fun z => C.wet (a z)) := by
    filter_upwards [eq,la] with z ez lz
    exact ez.trans (congrArg b.star.loc.pt lz.symm)
  have lim : Tendsto (fun z => C.wet (a z)) high (𝓝 (C.base.pt x)) := by
    have e : F (y ∘ c) = y := left.self_of_nhds
    have ht : Tendsto (fun z => C.wet (a z)) high (𝓝 (F (y ∘ c))) :=
      (hF.continuousAt.tendsto.comp tu).congr' lift
    rw [e] at ht
    exact ht
  have coord : ∀ᶠ z in high, Puiseux.q z = C.wet (a z) C.t := by
    filter_upwards [right.comp_tendsto tu,lift] with z hz h
    exact (congrFun hz none).symm.trans (congrArg (fun w : b.Y.Pt => w b.t) h)
  obtain ⟨f,m,cf,s⟩ := trace_imray (ca.and coord)
  exact ⟨C.wave x (a ∘ f) f
    (fun i hi => (s i hi).1.comp_continuousWithinAt (cf i hi)) cf
    (lim.comp (m.le.trans imray_le_high)) (fun i hi => (s i hi).2)⟩

variable [Current] {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
  {b} {V : Panel 2 S m} {L : Coeff b.star.U.H n}

theorem Comparison.inhabited [Nonempty m] (cmp : Comparison V b L) : Nonempty n := by
  obtain ⟨j,e,t,_⟩ := b.reach 1 one_ne_zero
  let C := coast b j t
  obtain ⟨a⟩ := wave_exists b j t ((Hom.id S).pt (S.loc S.zero))
  obtain ⟨l⟩ := cmp.link S b.star.U.H C.edge (.id _) (.id _) (.id _) rfl
    (congrArg Hom.ψ e.symm) 1 isUnit_one (map_one _) (mul_one _).symm
  obtain ⟨v,hv⟩ := l.onto S.zero a (fun _ => 1)
  by_contra hn
  have : IsEmpty n := not_nonempty_iff.mp hn
  have : v = 0 := Subsingleton.elim ..
  rw [this,Matrix.mulVec_zero] at hv
  exact zero_ne_one (congrFun hv (Classical.arbitrary m))

end JSP1045.Prym
#print axioms JSP1045.Prym.Comparison.inhabited
