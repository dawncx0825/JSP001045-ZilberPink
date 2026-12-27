/-
SPDX-License-Identifier: Apache-2.0
Portions adapted from OpenAI/math (OpenAI and contributors).
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/
  OAI/NumberTheory/Transcendence/MumfordTate/Example/Period.lean
  OAI/NumberTheory/Transcendence/IteratedPeriods/FrameComparison.lean
Changes for JSP1045. Deduce fiber frames directly from complex-period
base change by descent over fields. Restrict the comparison to matrices.
-/
module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.FamilyCalibration
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.PeriodPull
public import OAI.NumberTheory.Transcendence.Lefschetz.IntegralBasis
import OAI.NumberTheory.Transcendence.LinearAlgebra.BCCancel

@[expose] public section
noncomputable section
namespace JSP1045.Prym
open OAI.NumberTheory.Transcendence AlgebraicGeometry Module Matrix
open IteratedPeriods Cell CohomologyFamily

private lemma basis_descent {k K : Type*} [Field k] [Field K]
    {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module k M] [Module K N]
    {ι : Type*} [Fintype ι] {x : ι → M}
    {s : k →+* K} {f : M → N} (hf : IsBC s f) (h : FormsBasis K (fun i => f (x i))) :
    FormsBasis k x := by
  classical
  apply FormsBasis.of_bijective_linearCombination
  apply hf.bijective_of_bc
  exact ((Pi.basisFun k ι).formsBasis.bc_iff
    (hf.linearMap.comp (Fintype.linearCombination k x))).mpr (h.congr fun i => by
      simp [Fintype.linearCombination_apply])

variable {ι : Type} {B : RationalPrincipalOpen ι}

structure PeriodTest (X : CohomologyFamily B) : Prop where
  finite : Module.Finite B.R X.HN
  projective : Projective B.R X.HN
  per (x : B.domain) : IsBC (B.evaluate x) (X.period x)

namespace PeriodTest
variable {X : CohomologyFamily B} (cal : PeriodTest X)
  {n : Type} [Fintype n] {k : Type} [Field k] {s : k →+* ℂ}
  {x : B.domain} {φ : B.R →+* k} {Y : Cell (SchFT k)}

include cal in
omit [Fintype n] in
lemma exists_integral [HBFinite] (e : X.Frame n) (x : B.domain) :
    ∃ b : X.Mark n x, X.Integral b := by
  obtain ⟨d,b,h⟩ := X.cell.exists_integralBasis (B.toPoint x) X.d
  exact ⟨_,h.reindex ((X.cell.castBasis _ _ ℚ ℂ b).indexEquiv ((cal.per x).basis e))⟩

variable [Geo.Comparison]

include cal in
lemma exists_reads (f : Y.Along X.cell (Sp.map φ)) (c : f.IsCart)
    (h : s.comp φ = B.evaluate x) (e : X.Frame n) (b : X.Mark n x) :
    ∃ r, X.HasFiberFrames f h e b r := by
  let d := fun i => Y.fromN X.d (f.pullN X.d (e i))
  have hp (i) : Y.period s X.d (d i) = f.pullB ℂ X.d (pt_eq h) (X.period x (e i)) := by
    dsimp only [d]
    rw [← periodN_field]
    exact f.periodN_pullN h _
  have ss : FormsBasis ℂ (fun i => Y.period s X.d (d i)) := by
    refine ⟨((cal.per x).basis e).map (c.pullBEquiv ℂ X.d (pt_eq h)),funext fun i => ?_⟩
    rw [Basis.map_apply, IsBC.basis_apply]
    exact (hp i).symm
  have hd : FormsBasis k d := basis_descent (Frames.PeriodBC.bc Y s X.d) ss
  exact ⟨⟨b.map (c.pullBEquiv ℚ X.d (pt_eq h)),hd.basis⟩,congrFun hd.coe_basis,b.map_apply _⟩

variable {f : Along Y X.cell (Sp.map φ)} [DecidableEq n]
  (c : f.IsCart) {h : s.comp φ = B.evaluate x}
  {e : X.Frame n} {b : X.Mark n x} {r} (hr : X.HasFiberFrames f h e b r)

include c hr in
lemma displays_iff_eq_period (P : GL n ℂ) :
    X.Displays e b P ↔ P = r.period := by
  have d (i) : r.dc i = f.pullB ℂ X.d (pt_eq h) (X.period x (e i)) := by
    rw [Frames.dc,hr.d, ← periodN_field]
    exact f.periodN_pullN h _
  have cb (i) : r.bc i = f.pullB ℂ X.d (pt_eq h) (X.castB x (b i)) := by
    rw [Frames.bc, hr.b]
    exact f.postS_pullB X.d _ (algebraMap ℚ ℂ).toAddMonoidHom (b i)
  have dpy : X.Displays e b P ↔ Expresses P.val r.bc r.dc := by
    have inj := (c.bijective_pullB ℂ X.d (pt_eq h)).injective
    constructor
    · intro hp
      exact ⟨fun j => by simp only [d,cb,hp j,map_sum,map_smul]⟩
    · intro hp j
      apply inj
      simpa only [d,cb,map_sum,map_smul] using hp.eq j
  rw [dpy]
  exact ⟨fun z => Units.ext (z.unique r.expresses_period r.formsBasis_dc.linearIndependent),
    fun z => z.symm ▸ r.expresses_period⟩

include c hr in
lemma comparison_eq_period : X.comparison e b = r.period := by
  have s : ∃ P, X.Displays e b P := ⟨_,(displays_iff_eq_period c hr _).mpr rfl⟩
  rw [CohomologyFamily.comparison,dite_eq_left s]
  exact (displays_iff_eq_period c hr _).mp s.choose_spec

include cal in
lemma displays (e : X.Frame n) {x : B.domain} (b : X.Mark n x) (P) :
    X.Displays e b P ↔ P = X.comparison e b := by
  let g := X.cell.isCart_bc (Sp.map (B.evaluate x))
  obtain ⟨r,hr⟩ := cal.exists_reads _ g (RingHom.id_comp _) e b
  rw [comparison_eq_period g hr]
  exact displays_iff_eq_period g hr P

end PeriodTest
end JSP1045.Prym

#print axioms JSP1045.Prym.PeriodTest.displays
