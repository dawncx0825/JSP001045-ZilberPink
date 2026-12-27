import JSP1045.MarkFrobBoundary

/-! The arithmetic shift test at the level of étale cohomology
implies the corresponding matrix condition in arbitrary markings. -/
noncomputable section
set_option maxHeartbeats 15000
namespace JSP1045.FrobWeight

open AlgebraicGeometry CategoryTheory Matrix Module
open OAI.NumberTheory.Transcendence Cell PeriodBounds GeometricFamilies MarkedSystems
  IteratedPeriods IteratedPeriods.Etale Deep

variable {p : ℕ} [Fact p.Prime] {q : ℕ} {H : Hall} {n m : Type} [Fintype n] [Fintype m]
    [DecidableEq m] {X Y : Cell (SchFT H.A)} {i : ℤ}
    {b : Marking H n X i} {c : Marking H m Y i}
    {S : ArithmeticSystem p H m} {s : H.Mark} {u : Matrix m n ℚ}

private def et_coordinates {t : (Sp H.A).pt ℂ} {W : (Sp H.A).GeomPt}
    (v : (Sp W.Ω).pt ℂ) (h : W.hom.pt v = t) (x : X.Leg W) (y : Y.Leg W)
    (f : (x.cell.etTower p i).Hom (y.cell.etTower p i))
    (B : n → X.HB t ℚ i) (C : m → Y.HB t ℚ i) (u : Matrix m n ℚ) : Prop :=
  Expresses (u.map (algebraMap ℚ ℚ_[p]))
    (fun k => f.rat (x.arrow.etLift p i h (B k))) (fun k => y.arrow.etLift p i h (C k))

omit [Fintype n] [DecidableEq m] in
private lemma pull_coordinates [ConnectingMapLaws] {t : (Sp H.A).pt ℂ}
    {j : Y ⟶ X} (l : ShearRoutes j (Arch.toGeomPt t))
    {B : n → X.HB t ℚ i} {C : m → Y.HB t ℚ i} (p : ℕ) [Fact p.Prime]
    (hu : Expresses u (pullB t ℚ i j ∘ B) C) :
    et_coordinates (W := Arch.toGeomPt t) _ (pt_idC t) l.r l.l (l.pull p i) B C u := by
  unfold et_coordinates
  refine (hu.mapₛₗ (l.l.arrow.etLift p i (pt_idC t))).congr_left fun z => ?_
  exact ((ConnectingMapLaws.pull_cmp p i l).rational (B z)).symm

lemma shift_loop [BettiMarkingLaws] [ConnectingMapLaws]
    {j : Y ⟶ X} (l : ShearRoutes j (H.port (H.loc s)))
    (hs : c.DefinesArithmeticTransport S)
    (hu : Expresses u (pullB (H.seat (H.loc s)) ℚ i j ∘ b.b s) (c.b s))
    (a : H.Route (H.loc s) (H.loc s))
    (test : ShiftTower q (l.pull p i) (hs.ready.transportTower p i l.l l.l a)) :
    ∃ A : Matrix n m ℚ_[p], u.map (algebraMap ℚ ℚ_[p]) * A =
      (S.tr s s a).val - (q:ℚ_[p]) • (1 : Matrix m m ℚ_[p]) := by
  let w := hs.ready.transportTower p i l.l l.l a
  have ew : Expresses (S.tr s s a).val (w.rat ∘ c.et p s l.l) (c.et p s l.l) :=
    ⟨hs.tr s s a l.l l.l⟩
  have eu : et_coordinates (W := H.port (H.loc s)) _ (pt_idC (H.seat (H.loc s))) l.r l.l
      (l.pull p i) (b.b s) (c.b s) u :=
    pull_coordinates (H := H) (t := H.seat (H.loc s)) (B := b.b s) (C := c.b s) l p hu
  unfold et_coordinates at eu
  obtain ⟨v,hv,_⟩ := BettiMarkingLaws.basis p c s l.l
  obtain ⟨z,hz,_⟩ := BettiMarkingLaws.basis p b s l.r
  exact shift_matrix (g := w.rat) (u := (l.pull p i).rat) (c := c.et p s l.l)
    (d := b.et p s l.r) ⟨v,hv⟩ ⟨z,hz⟩ eu ew test

end JSP1045.FrobWeight
#print axioms JSP1045.FrobWeight.shift_loop
