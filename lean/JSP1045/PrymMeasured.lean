/-
SPDX-License-Identifier: Apache-2.0
The construction on prescribed sectors adapts the proof of wrap from
OpenAI/math (OpenAI and contributors).
https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Jacobi/PeriodGeneration/PeriodSystem.lean
Changes for JSP1045. Share one fixed sector cover across an ambient
system, a subobject, and a quotient with a distinguished Tate summand.
-/
module

public import JSP1045.PrymTensor
public import JSP1045.BoxAt
public import OAI.AlgebraicGeometry.ZilberPink.Period.PlusTateGood
import all OAI.AlgebraicGeometry.ZilberPink.Jacobi.PeriodGeneration.PeriodSystem
import OAI.AlgebraicGeometry.ZilberPink.Period.Presentation
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.FlagCalculus

@[expose] public section
noncomputable section
namespace JSP1045.Prym

open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FlagInterpolation
open OAI.AlgebraicGeometry.ZilberPink FlagGeneration FlagRealization
open Period DegreeEstimates Jacobi.PeriodGeneration Coefficients

variable {H : Hall} {i m n k : FI}

structure Prepared (V : Panel 2 H n) : Prop where
  sound : V.Sound
  moderate : Moderate V.P
  four : LevelFour V.toArithmeticSystem
  weight : ∃ w : n → ℤ, ∀ s p, (V.fiber s).W p = std (-w) (-p)
  grade : ∃ d : n → ℤ, ∀ s, (V.fiber s).F = push (V.P s).val (std d)

def pack (V : Panel 2 H n) (r : i → H.A) (c : Cover (box r))
    (w d : n → ℤ) (ω : Form i n) (k : ℕ) : Box i V :=
  ⟨r,w,d,ω,c,k⟩

theorem Prepared.shared {V : Panel 2 H n} (fr : Prepared V) (r : i → H.A)
    (c : Cover (box r)) (h : Algebra.adjoin H.E (Set.range r) = ⊤) :
    ∃ w d ω k, (pack V r c w d ω k).X.Good := by
  obtain ⟨w,W⟩ := fr.weight
  obtain ⟨d,F⟩ := fr.grade
  obtain ⟨k,wk,dk,y⟩ := ((scale w).and ((scale d).and (grow h fr.moderate c))).exists
  obtain ⟨ω,cf,g,a⟩ := exists_form h fr.sound F
  exact ⟨w,d,ω,k,h,fr.four,W,F,wk,dk,fr.sound,cf,g,a,c.fin,c.cover,c.sa,c.isOpen,
    c.preconnected,c.section_lift,c.continuousOn,y⟩

variable [Tangent.Current] {Y : Panel 2 H m} {Q : Panel 2 H n} {V : Panel 2 H k}

set_option maxHeartbeats 500000 in
theorem shared_native (b : Box i Y) (good : b.X.Good) (real : Native RealizableData b.X)
    (hi : Complex.I ∈ H.E) (middle : Prepared Q) (target : Prepared V)
    (e : TensorExpr) (f : Q.Map (pan Y e)) (inj : f.Mono)
    (h : Q.Map (V.sum (.tate _ _ 1))) (sur : h.Epi) :
    ∃ a : Box i V, a.coord = b.coord ∧ a.X.Good ∧ Native RealizableData a.X.plusTate := by
  obtain ⟨w,d,ω,l,A⟩ := target.shared b.coord b.c good.adjoin
  obtain ⟨w',d',ω',l',B⟩ := middle.shared b.coord b.c good.adjoin
  let a := pack V b.coord b.c w d ω l
  let X : SystemData := ⟨i,a.X.plusTate⟩
  let P : Companion X := ⟨m,Y,b.weight,b.grade,b.ω,b.bud⟩
  let R : Companion X := ⟨n,Q,w',d',ω',l'⟩
  refine ⟨a,rfl,A,?_⟩
  exact native_subquotient (P.expr e) R (A.plusTate hi) (good.tensorSystem e) B
    f inj h sur (native_tensor e real)

end JSP1045.Prym
#print axioms JSP1045.Prym.shared_native
