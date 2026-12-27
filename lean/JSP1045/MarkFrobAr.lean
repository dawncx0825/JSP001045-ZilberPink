/-
SPDX-License-Identifier: Apache-2.0
The intertwining calculation adapts OpenAI/math (OpenAI and contributors).
https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/GeometricFamilies/Marking/Systems.lean
Changes for JSP1045. Work with a single arithmetic loop independently
of de Rham or Hodge data and extend the resulting identity to complex matrices.
-/
import JSP1045.MarkWeightTest
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Marking.Functoriality
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Marking.ConnectingMaps

/-! Betti pullback matrices on a single fiber intertwine arithmetic
transport around every loop at that fiber. The argument adapts
PeriodBounds.GeometricFamilies.Score.Leads.ar to a fixed fiber using
only the arithmetic part of the marking. -/
set_option maxHeartbeats 12500
noncomputable section
namespace JSP1045.FrobWeight

open AlgebraicGeometry CategoryTheory Matrix Module
open OAI.NumberTheory.Transcendence Cell PeriodBounds GeometricFamilies MarkedSystems
  IteratedPeriods IteratedPeriods.Etale Arith.Local

variable {p : ℕ} [Fact p.Prime] {H : Hall} {n m : Type} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    {X Y : Cell (SchFT H.A)} {i j : ℤ}
    {b : Marking H n X i} {c : Marking H m Y j}
    {R : ArithmeticSystem p H n} {S : ArithmeticSystem p H m}
    {s : H.Mark} {u : Matrix m n ℚ}

private lemma map_square {K : Type} [Field K] [CharZero K] (σ : K →+* ℂ)
    {C : GL n K} {D : GL m K}
    (ar : D.val * u.map (algebraMap ℚ K) = u.map (algebraMap ℚ K) * C.val) :
    u.map (algebraMap ℚ ℂ) * (GeneralLinearGroup.map σ C).val =
      (GeneralLinearGroup.map σ D).val * u.map (algebraMap ℚ ℂ) := by
  change u.map (algebraMap ℚ ℂ) * C.val.map σ =
    D.val.map σ * u.map (algebraMap ℚ ℂ)
  have mm : (u.map (algebraMap ℚ K)).map σ = u.map (algebraMap ℚ ℂ) := by
    change u.map (σ.comp (algebraMap ℚ K)) = _
    rw [show σ.comp (algebraMap ℚ K) = algebraMap ℚ ℂ from Subsingleton.elim ..]
  rw [← mm, ← Matrix.map_mul, ← Matrix.map_mul,ar]

private def SquareAt {t : (Sp H.A).pt ℂ} {W : (Sp H.A).GeomPt}
    (v : (Sp W.Ω).pt ℂ) (h : W.hom.pt v = t) (x : X.Leg W) (y : Y.Leg W)
    (f : (x.cell.etTower p i).Hom (y.cell.etTower p j))
    (B : n → X.HB t ℚ i) (C : m → Y.HB t ℚ j) (u : Matrix m n ℚ) : Prop :=
  Expresses (u.map (algebraMap ℚ ℚ_[p]))
    (fun k => f.rat (x.arrow.etLift p i h (B k))) (fun k => y.arrow.etLift p j h (C k))

omit [Fintype n] [DecidableEq n] [DecidableEq m] in
private lemma express_et {t : (Sp H.A).pt ℂ}
    {x : X.Leg (Arch.toGeomPt t)} {y : Y.Leg (Arch.toGeomPt t)}
    {g : (K : Type) → [Ring K] → X.HB t K i →ₗ[K] Y.HB t K j}
    {f : (x.cell.etTower p i).Hom (y.cell.etTower p j)} (cmp : Accord (x := t) x y g f)
    {B : n → X.HB t ℚ i} {C : m → Y.HB t ℚ j}
    (hu : Expresses u (g ℚ ∘ B) C) :
    SquareAt (W := Arch.toGeomPt t) _ (pt_idC t) x y f B C u := by
  unfold SquareAt
  refine (hu.mapₛₗ (y.arrow.etLift p j (pt_idC t))).congr_left fun z => ?_
  exact (cmp.rational (B z)).symm

open Deep in
lemma intertwine_loop [BettiMarkingLaws]
    (hr : b.DefinesArithmeticTransport R) (hs : c.DefinesArithmeticTransport S)
    {x : X.Leg (H.port (H.loc s))} {y : Y.Leg (H.port (H.loc s))}
    {g : (K : Type) → [Ring K] → X.HB (H.seat (H.loc s)) K i →ₗ[K] Y.HB (H.seat (H.loc s)) K j}
    {f : (x.cell.etTower p i).Hom (y.cell.etTower p j)} (cmp : Accord (x := H.seat (H.loc s)) x y g f)
    (hu : Expresses u (g ℚ ∘ b.b s) (c.b s))
    (a : H.Route (H.loc s) (H.loc s))
    (e : (hs.ready.transportTower p j y y a).comp f =
      f.comp (hr.ready.transportTower p i x x a)) :
    u.map (algebraMap ℚ ℂ) * (GeneralLinearGroup.map (stdEmb p) (R.tr s s a)).val =
      (GeneralLinearGroup.map (stdEmb p) (S.tr s s a)).val * u.map (algebraMap ℚ ℂ) := by
  let r := hr.ready.transportTower p i x x a
  let w := hs.ready.transportTower p j y y a
  have er : Expresses (R.tr s s a).val (r.rat ∘ b.et p s x) (b.et p s x) := ⟨hr.tr s s a x x⟩
  have ew : Expresses (S.tr s s a).val (w.rat ∘ c.et p s y) (c.et p s y) := ⟨hs.tr s s a y y⟩
  have eu : SquareAt (W := H.port (H.loc s)) _ (pt_idC (H.seat (H.loc s))) x y f
      (b.b s) (c.b s) u := express_et (H := H) (t := H.seat (H.loc s)) (B := b.b s) (C := c.b s)
    (n := n) (m := m) (u := u) (x := x) (y := y) (p := p) (f := f) (g := g) cmp hu
  unfold SquareAt at eu
  obtain ⟨v,hv,_⟩ := BettiMarkingLaws.basis p c s y
  have ar : (S.tr s s a).val * u.map (algebraMap ℚ ℚ_[p]) =
      u.map (algebraMap ℚ ℚ_[p]) * (R.tr s s a).val := by
    refine (er.map f.rat).square ew ((eu.map w.rat).congr_left fun z => ?_) eu
      (hv ▸ v.linearIndependent)
    have comm := congrArg (fun z0 => z0.rat (b.et p s x z)) e
    rw [ATower.Hom.comp_rat, ATower.Hom.comp_rat] at comm
    exact comm
  exact map_square (C := R.tr s s a) (D := S.tr s s a) (u := u) (stdEmb p) ar

variable [BettiMarkingLaws] [ConnectingMapLaws]
  {d : Marking H m Y i} {f : Y ⟶ X}

private def routes (f : Y ⟶ X) (s : H.Mark) : ShearRoutes f (H.port (H.loc s)) :=
  ⟨⟨_,_,Y.isCart_bc _⟩, ⟨_,_,X.isCart_bc _⟩, _, Along.comm_bc ..⟩

lemma pull_loop (hr : b.DefinesArithmeticTransport R) (hs : d.DefinesArithmeticTransport S)
    (hu : Expresses u (pullB (H.seat (H.loc s)) ℚ i f ∘ b.b s) (d.b s))
    (a : H.Route (H.loc s) (H.loc s)) :
    u.map (algebraMap ℚ ℂ) * (GeneralLinearGroup.map (stdEmb p) (R.tr s s a)).val =
      (GeneralLinearGroup.map (stdEmb p) (S.tr s s a)).val * u.map (algebraMap ℚ ℂ) :=
  intertwine_loop hr hs (ConnectingMapLaws.pull_cmp p i (routes f s)) hu a
    (ConnectingMapLaws.pull_ar ..)

lemma delta_loop {f : X ⟶ Y} {d : Marking H m (cone f) j}
    (hr : b.DefinesArithmeticTransport R) (hs : d.DefinesArithmeticTransport S)
    {h : i+1=j} (hu : Expresses u (δB (H.seat (H.loc s)) ℚ f h ∘ b.b s) (d.b s))
    (a : H.Route (H.loc s) (H.loc s)) :
    u.map (algebraMap ℚ ℂ) * (GeneralLinearGroup.map (stdEmb p) (R.tr s s a)).val =
      (GeneralLinearGroup.map (stdEmb p) (S.tr s s a)).val * u.map (algebraMap ℚ ℂ) :=
  intertwine_loop hr hs (ConnectingMapLaws.connecting_cmp p h (routes f s)) hu a
    (ConnectingMapLaws.connecting_ar ..)

end JSP1045.FrobWeight
#print axioms JSP1045.FrobWeight.pull_loop
#print axioms JSP1045.FrobWeight.delta_loop
