/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math (OpenAI and contributors).
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/
  OAI/NumberTheory/Transcendence/PeriodRelations/Reconstruction/Chevalley.lean
  OAI/NumberTheory/Transcendence/GeometricPeriods/HodgeVariation/UniformGenerators.lean
  OAI/NumberTheory/Transcendence/GeometricPeriods/HodgeVariation/VectorTest.lean
  OAI/AlgebraicGeometry/ZilberPink/MumfordTate/LineTest.lean
  OAI/AlgebraicGeometry/ZilberPink/MumfordTate/Detection.lean
Changes for JSP1045. Ordinary imports and separate Direct namespaces.
Use the single-fibre cut and projective stabilizer comparison. Retain
the full detector, including scheme points and the original stock bound.
-/

import OAI.NumberTheory.Transcendence.Groups.Moment
import OAI.NumberTheory.Transcendence.Groups.Hodge.Sub
import OAI.NumberTheory.Transcendence.Groups.Hodge.Closed
import OAI.NumberTheory.Transcendence.Groups.Hodge.Generate
import OAI.NumberTheory.Transcendence.Groups.Hodge.Growth
import OAI.NumberTheory.Transcendence.Groups.Hodge.Action
import OAI.NumberTheory.Transcendence.Groups.WeightedBasis
import OAI.NumberTheory.Transcendence.Groups.VecDescent
import OAI.NumberTheory.Transcendence.Groups.Group.Quotient
import OAI.NumberTheory.Transcendence.Groups.RSys.LineChevalley
import OAI.NumberTheory.Transcendence.Groups.RSys.Rational
import OAI.NumberTheory.Transcendence.Groups.RSys.Cyclic
import OAI.NumberTheory.Transcendence.MumfordTate.A.HodgeAssembly
import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.HodgeRange
import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.ShortInvariant
import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.DirectSums
import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.TensorPower
import OAI.NumberTheory.Transcendence.MumfordTate.A.DegreeBound
import OAI.NumberTheory.Transcendence.GeometricPeriods.HodgeVariation.Equations
import JSP1045.ArithCut
import JSP1045.ArithComparison

noncomputable section
namespace OAI.NumberTheory.Transcendence.GeometricPeriods.Direct
open OAI.NumberTheory.Transcendence Groups Matrix

variable {n : Type} [DecidableEq n] [Fintype n]

namespace Test

/-- Line (s = all) or vector (s = {1}) criterion for membership in G. -/
def Tester (s : Set ℂ) (G : Subgroup (GL n ℂ)) (e : TensorExpr) : Prop :=
  ∃ v : e.idx n → ℂ, IsRationalPoint ℚ v ∧ v ≠ 0 ∧
    ∀ g, g ∈ G ↔ ∃ c ∈ s, c • v = (e.eval g).val *ᵥ v

abbrev Line (G : Subgroup (GL n ℂ)) := Tester Set.univ G

abbrev Vector (G : Subgroup (GL n ℂ)) := Tester {1} G

section

variable {s : Set ℂ} {G : Subgroup (GL n ℂ)} {e f : TensorExpr}

lemma line_iff : Line G e ↔
    ∃ v : e.idx n → ℂ, IsRationalPoint ℚ v ∧ v ≠ 0 ∧
      ∀ g, g ∈ G ↔ (e.eval g).val *ᵥ v ∈ ℂ ∙ v := by
  simp [Line, Tester, Submodule.mem_span_singleton]

lemma vector_iff : Vector G e ↔
    ∃ v : e.idx n → ℂ, IsRationalPoint ℚ v ∧ v ≠ 0 ∧
      ∀ g, g ∈ G ↔ (e.eval g).val *ᵥ v = v := by
  unfold Vector Tester
  refine exists_congr fun v => and_congr Iff.rfl <| and_congr Iff.rfl <|
    forall_congr' fun g => iff_congr Iff.rfl ?_
  simp only [Set.mem_singleton_iff, exists_eq_left, one_smul]
  exact eq_comm

lemma either (h : Tester s G e ∨ Tester s G f) : Tester s G (e.plus f) := by
  rcases h with ⟨v,hv,hn,h⟩ | ⟨w,hw,hn,h⟩
  · refine ⟨Sum.elim v 0, ?_, fun h0 => hn (funext fun i => congrFun h0 (.inl i)), fun g => ?_⟩
    · intro σ hσ
      ext (i|j)
      · exact congrFun (hv σ hσ) i
      · exact map_zero σ
    · rw [TensorExpr.eval_plus, glSum_val, fromBlocks_mulVec_sumElim_diag,
        mulVec_zero, h]
      simp [funext_iff, TensorExpr.idx]
  · refine ⟨Sum.elim 0 w, ?_, fun h0 => hn (funext fun i => congrFun h0 (.inr i)), fun g => ?_⟩
    · intro σ hσ
      ext (i|j)
      · exact map_zero σ
      · exact congrFun (hw σ hσ) j
    · rw [TensorExpr.eval_plus, glSum_val, fromBlocks_mulVec_sumElim_diag,
        mulVec_zero, h]
      simp [funext_iff, TensorExpr.idx]

/-- Direct sum. -/
def combine (l : List TensorExpr) := l.foldr TensorExpr.plus TensorExpr.one

lemma combine_spec {l : List TensorExpr} (he : e ∈ l) (h : Tester s G e) :
    Tester s G (combine l) := by
  induction l with
  | nil => simp at he
  | cons f l ih =>
    apply either
    rcases List.mem_cons.mp he with rfl|he
    · exact Or.inl h
    · exact Or.inr (ih he)

end

end Test

namespace Yard
lemma line_of {G : Subgroup (GL n ℂ)} {e}
    (h : Test.Line G e) : LineTest G e := by
  obtain ⟨v,r,p,f⟩ := Test.line_iff.mp h
  obtain ⟨v,rfl⟩ := isRationalPoint_vec_iff.mp r
  have hn : v ≠ 0 := by
    rintro rfl
    exact p (map_zero _)
  refine ⟨v,hn,f,fun {A} _ _ g =>
    ((Line.Graph.cuts hn hn f).points g).2.2.2.trans ?_⟩
  exact exists_congr (fun _ => eq_comm)

end Yard

namespace Tow
open Line.Graph
lemma vector {G : Subgroup (GL n ℂ)} {e} (h : Test.Vector G e) : TensorTest G e := by
  obtain ⟨v,r,p,f⟩ := Test.vector_iff.mp h
  obtain ⟨v,rfl⟩ := isRationalPoint_vec_iff.mp r
  have hn : v ≠ 0 := by
    rintro rfl
    exact p (map_zero _)
  let d := TensorExpr.plus .one e
  let w : d.idx n → ℚ := Sum.elim (fun _ => 1) v
  have nz : w ≠ 0 := fun z => one_ne_zero (α := ℚ) (congrFun z (Sum.inl ()))
  have key {A : Type} [CommRing A] [Algebra ℚ A] (g : GL n A) (a : A) :
      a • bar w A = (d.eval g).val *ᵥ bar w A ↔
        a = 1 ∧ (e.eval g).val *ᵥ bar v A = bar v A := by
    have ew : bar w A = Sum.elim (fun _ => 1) (bar v A) := by
      ext (i|j)
      · exact map_one (algebraMap ℚ A)
      · rfl
    unfold d
    rw [ew, TensorExpr.eval_plus, glSum_val, fromBlocks_mulVec_sumElim_diag,
      TensorExpr.eval_one, Units.val_one, one_mulVec]
    constructor
    · intro ha
      have ea : a = 1 := by simpa using congrFun ha (Sum.inl ())
      subst a
      rw [one_smul] at ha
      exact ⟨rfl, funext fun j => congrFun ha.symm (Sum.inr j)⟩
    · rintro ⟨rfl,hg⟩
      rw [hg, one_smul]
  have c : Cuts d w w G := cuts nz nz (fun g => (f g).trans (by
    rw [Submodule.mem_span_singleton]
    change _ ↔ ∃ a, a • bar w ℂ = (d.eval g).val *ᵥ bar w ℂ
    simp only [key]
    exact ⟨fun h => ⟨_,rfl,h⟩, by rintro ⟨a,-,h⟩; exact h⟩))
  refine ⟨v,hn,f,fun {A} _ _ g => (c.points g).2.2.2.trans
    ⟨?_, fun h => ⟨1,(key g (1 : A)).mpr ⟨rfl,h⟩⟩⟩⟩
  rintro ⟨a,h⟩
  exact ((key g a.val).mp h).2

end Tow

end OAI.NumberTheory.Transcendence.GeometricPeriods.Direct
end

/-!
# Bounding line tester syntax

Close adaptation of PeriodRelations Reconstruction `Test.line_cut`, `Test.wedge`,
GeometricPeriods Yard, and `exists_coeff_polys`. As in Yard, we reuse the IteratedPeriods
word-length and cut strategy directly; here we track stock explicitly.
-/

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.MumfordTate.Direct

open Period Matrix OAI.NumberTheory.Transcendence Groups

open GeometricPeriods TPower OAI.NumberTheory.Transcendence.GeometricPeriods.Direct

variable {n : Type} [DecidableEq n] [Fintype n]

lemma seed_stock (l : List n) : stock (Moment.seed l).e = 5*l.length+1 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    change 4 + stock (Moment.seed l).e + 1 = _
    rw [List.length_cons, ih]
    omega

lemma moment_stock (l : List n) (d) :
    stock (Moment.full l d).e = (5*l.length+2)*d+1 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change stock (Moment.full l d).e + stock (Moment.seed l).e + 1 = _
    rw [ih, seed_stock, mul_add]
    omega

lemma combo {k : ℕ} (l : List TensorExpr) (h : ∀ e ∈ l, stock e ≤ k) :
    stock (Test.combine l) ≤ (k+1)*l.length + 1 := by
  induction l with
  | nil => exact le_rfl
  | cons e l ih =>
    rw [List.forall_mem_cons] at h
    specialize ih h.2
    change stock e + stock (Test.combine l) + 1 ≤ _
    rw [List.length_cons, mul_add]
    have := h.1
    omega

lemma wedge (n : Type) [DecidableEq n] [Fintype n] (e : TensorExpr) (p : ℕ) (hp : Fintype.card (e.idx n) ≤ p) :
    ∃ f, stock f ≤ ((stock e + 1)*p+1+1)*(p+1)+1 ∧ ∀ (G : Subgroup (GL n ℂ)) (S : Submodule ℂ (e.idx n → ℂ)),
      DefinedOver ℚ (SetLike.coe S) →
      (∀ g, g ∈ G ↔ MatStable (e.eval g).val S) → Test.Line G f := by
  refine ⟨Test.combine ((List.range (p + 1)).map (tensorPowerExpr e)), ?_, fun G S hS hG => ?_⟩
  · simpa only [List.length_map, List.length_range] using combo (k := (stock e + 1)*p+1)
      ((List.range (p + 1)).map (tensorPowerExpr e)) (by
        simp only [List.mem_map,List.mem_range]
        rintro _ ⟨r,h,rfl⟩
        rw [stock_tensorPowerExpr]
        gcongr
        omega)
  let i := route n e
  let r := Module.finrank ℂ S
  have hr : r ≤ Fintype.card (e.idx n) := by simpa using S.finrank_le
  apply Test.combine_spec (List.mem_map.mpr ⟨r, List.mem_range.mpr (by omega), rfl⟩)
  obtain ⟨v, hv, hn, hw⟩ := hS.plucker_tensor r rfl
  refine Test.line_iff.mpr ⟨v ∘ i r, fun σ hσ => congrArg (· ∘ i r) (hv σ hσ),
    fun h => hn ((i r).surjective.injective_comp_right h), fun g => ?_⟩
  rw [hG, hw, eval_tensorPowerExpr, submatrix_mulVec_equiv, Function.comp_assoc, Equiv.self_comp_symm,
    Function.comp_id, Submodule.mem_span_singleton, Submodule.mem_span_singleton]
  exact exists_congr (fun _ => (i r).surjective.injective_comp_right.eq_iff.symm)

def yardstick (r b : ℕ) : ℕ :=
  let w := (5*r+2)*A3.connectedBound r b + 1
  let p := (r+2)^w
  ((w+1)*p+1+1)*(p+1)+1

lemma line (n : Type) [DecidableEq n] [Fintype n] (b : ℕ) :
    ∃ e, stock e ≤ yardstick (Fintype.card n) b ∧
      ∀ M : MHS n, Reach M b → LineTest M.mt e := by
  let l : List n := Finset.univ.toList
  let d := A3.connectedBound (Fintype.card n) b
  let μ := Moment.full l d
  let e := μ.e
  let u := μ.input
  obtain ⟨f,bd,hf⟩ := wedge n e _ (dimensionBound n e)
  refine ⟨f,?_,fun M reach => Yard.line_of ?_⟩
  · simpa only [yardstick, e, μ, moment_stock, l, Finset.length_toList, Finset.card_univ] using bd
  let G := M.mt
  have := assemblyStepRatGenMHS
  have hc := Yard.cut reach
  have hG := M.definedOver_mt
  let H := G.map e.eval
  let x : e.idx n → ℂ := fun i => u i
  have hH : DefinedOver ℚ (SetLike.coe H) :=
    hG.image (fun σ _ => e.twist_eval σ)
  have hx : DefinedOver ℚ {x} :=
    definedOver_singleton_iff.mpr fun σ _ => funext fun _ => map_intCast σ _
  apply hf G (glOrbitSpan H {x}) (hH.glOrbitSpan hx)
  refine fun g => ⟨fun hg => matStable_glOrbitSpan H _ ⟨_, hg, rfl⟩, fun stable =>
    hc _ (fun p hp hd => ?_)⟩
  obtain ⟨v,rfl⟩ := (Moment.exists_expand_full_iff (l := l) (by simp [l]) d p).mpr hd
  have hv z : MvPolynomial.aeval (glEntries z) (μ.expand v) =
      (algebraMap ℚ ℂ ∘ v) ⬝ᵥ ((e.eval z).val *ᵥ x) :=
    (μ.aeval_expand z v).trans (by rw [← (Moment.works_full z l d).input_eq])
  rw [hv]
  refine eq_of_mem_glOrbitSpan H _ (stable (mem_glOrbitSpan _ _ rfl))
    (f := dotProductEquiv ℂ _ _) (g := 0) ?_
  rintro _ ⟨y, hy, rfl⟩ _ rfl
  exact (hv y).symm.trans (mem_GLRelations.mp hp y hy)

end OAI.AlgebraicGeometry.ZilberPink.MumfordTate.Direct
end

/-!
# A tensor detector of bounded syntax

`tester` adapted closely from GeometricPeriods Tow.
-/

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.MumfordTate.Direct

open Period Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open scoped Matrix.Norms.Elementwise

open GeometricPeriods OAI.NumberTheory.Transcendence.GeometricPeriods.Direct

lemma tester {n : Type} [DecidableEq n] [Fintype n]
    {M : MHS n} {k} (peg : TateCoordinate M k)
    {e} {b} (h : LineTest M.mt e) (r : Reach (M.eval e) b) :
    TensorTest M.mt (e.tens (tateExpression b)) := by
  obtain ⟨v₀,n₀,c,-⟩ := h
  let v := algebraMap ℚ ℂ ∘ v₀
  have rv : IsRationalPoint ℚ v := isRationalPoint_vecMap _
  have nv : v ≠ 0 := fun z => n₀ (funext fun i => (algebraMap ℚ ℂ).injective
    ((congrFun z i).trans (map_zero _).symm))
  have real : star v = v := rv Complex.conjAe.toRingEquiv (.rat _)
  have stable z : ((M.eval e).action z).val *ᵥ v ∈ ℂ ∙ v := by
    rw [MHS.eval_action]
    exact (c _).mp (subset_zSubgroupClosureOver ℚ _ (Set.mem_range_self z))
  obtain ⟨a,ha⟩ := MHS.line_real real stable
  let w : (tateExpression b).idx n → ℂ := Pi.single (tip k b a) (1 : ℂ)
  have le : a.natAbs ≤ b := r (a,a) (by intro hz; rw [hz, Submodule.mem_bot] at ha; contradiction)
  have nw : w ≠ 0 := fun h => one_ne_zero (α:=ℂ) (by simpa [w] using congrFun h (tip k b a))
  have rw : IsRationalPoint ℚ w := by
    intro σ _
    funext i
    change σ (w i) = w i
    simp only [w, Pi.single_apply]
    split <;> simp
  have q := rv.vecTensor rw
  refine Tow.vector (Test.vector_iff.mpr ⟨_, q, vecTensor_ne_zero nv nw, fun g => ⟨?_, ?_⟩⟩)
  · apply fixes_tensor_zSubgroupClosureOver _ q
    rintro _ ⟨z,rfl⟩
    exact twist peg le ha z
  · intro hg
    rw [TensorExpr.eval_tens, glTens_val, kronecker_mulVec_vecTensor] at hg
    exact (c g).mpr (mem_span_of_vecTensor_eq hg (gl_mulVec_ne_zero _ nw))

def sweepLimit (r b : ℕ) : ℕ :=
  let w := yardstick r b
  let s := w + (7*(w*b) + 1) + 1
  2*(r+2)^s + 1 + s + 1

/-- The syntax bound is an explicit arithmetic expression in rank and width. -/
theorem sweep {i : FI} {X : AffineSystem i}
    (h : X.Good) (tate : X.HasTate) :
    ∃ e, HasDetector X e ∧ stock e ≤ sweepLimit (Fintype.card X.n) X.bud := by
  obtain ⟨_,g,-⟩ := tate
  obtain ⟨f,b,t⟩ := line X.n X.bud
  let y := f.tens (tateExpression (cost f * X.bud))
  have a s : TensorTest (X.V.fiber s).mt y :=
    tester (g s) (t _ (reach h s)) (tensor_reach h s f)
  refine ⟨_, sweep_layers a, ?_⟩
  let w := yardstick (Fintype.card X.n) X.bud
  have j : stock y ≤ w + (7*(w*X.bud)+1)+1 := by
    unfold y
    rw [stock, stock_coil]
    have l : cost f ≤ w := (cost_le_stock _).trans b
    gcongr
  unfold layers
  rw [stock, stock_unitsExpr]
  exact Nat.succ_le_succ (Nat.add_le_add
    (Nat.succ_le_succ (Nat.mul_le_mul_left _
      ((dimensionBound _ _).trans (Nat.pow_le_pow_right (by omega) j)))) j)

end OAI.AlgebraicGeometry.ZilberPink.MumfordTate.Direct
end
