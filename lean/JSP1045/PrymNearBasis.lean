import JSP1045.PrymNearTransfer
import OAI.NumberTheory.Transcendence.Lefschetz.TransportAlong

/-! Cartesian change of relative Betti marking. The comparison lives
on the whole ordinary face, before imposing a tangential edge. -/
noncomputable section
set_option maxHeartbeats 320000
namespace JSP1045.Prym.FaceFrame
open AlgebraicGeometry CategoryTheory Matrix Module
open OAI.NumberTheory.Transcendence Cell PeriodBounds GeometricFamilies MarkedSystems
open MarkedSmoothing

variable {D H : Hall} {S : Scheme.{0}} {u : S ⟶ Sp H.A}
    {A : Cell (SFT S)} {X : Cell (SchFT H.A)}
    {n : Type} [Fintype n] [DecidableEq n] {i : ℤ}
    {f : C(D.Pt,S.pt ℂ)} (j : Pass D H) (k : Cell.Along A X u) (ck : k.IsCart)
    (hh : ∀ x, u.pt (f x) = H.seat (j.pt x))
    (m : Marking H n X i) {Q : ArithmeticSystem 2 H n}

def coord (s : D.Mark) : (n → ℚ) ≃ₗ[ℚ] A.HB (f (D.loc s)) ℚ i :=
  (m.b (j.lift s)).equivFun.symm.trans
    (ck.pullBEquiv ℚ i ((hh _).trans (congrArg H.seat (j.loc_lift s).symm)))

lemma coord_apply (s : D.Mark) (v : n → ℚ) :
    coord j k ck hh m s v =
      k.pullB ℚ i ((hh _).trans (congrArg H.seat (j.loc_lift s).symm))
      ((m.b (j.lift s)).equivFun.symm v) := rfl

variable (a : A.Stiff (SFT.anOver S) f) (b : X.Stiff (SFT.anOver _) H.seat)
    (fr : m.DefinesArithmeticTransport Q)

include b fr in
theorem flat {s t : D.Mark} (p : Path.Homotopic.Quotient (D.loc s) (D.loc t))
    (v : n → ℚ) :
    a.tr ℚ i p (coord j k ck hh m s v) =
      coord j k ck hh m t (((Q.pull j).betti s t p).val *ᵥ v) := by
  induction p with | mk p =>
    let q := (p.map j.pt.continuous).cast (j.loc_lift s) (j.loc_lift t)
    have qh : (Path.Homotopic.Quotient.mk p).map j.pt ≍ Path.Homotopic.Quotient.mk q :=
      (Path.Homotopic.Quotient.cast_heq (j.loc_lift s) (j.loc_lift t)
        (γ := (Path.Homotopic.Quotient.mk p).map j.pt)).symm
    have qv : b.tr ℚ i (.mk q) ((m.b (j.lift s)).equivFun.symm v) =
        (m.b (j.lift t)).equivFun.symm ((Q.betti (j.lift s) (j.lift t) (.mk q)).val *ᵥ v) := by
      rw [Basis.equivFun_symm_apply,Basis.equivFun_symm_apply,map_sum]
      simp_rw [map_smul]
      exact (frame_path b fr _ _ q).mulVec v
    rw [coord_apply,coord_apply,Q.pull_betti j s t _ (.mk q) qh,← qv]
    exact (k.pullB_trPath ℚ i a b p q (fun r => hh _) _ _ _).symm

include b fr in
theorem flat_mark {T : Hall} (g : Pass T D) {s t : T.Mark}
    (p : Path.Homotopic.Quotient s t) (v : n → ℚ) :
    a.tr ℚ i ((p.map g.lift).map D.loc) (coord j k ck hh m (g.lift s) v) =
      coord j k ck hh m (g.lift t) v := by
  rw [flat j k ck hh m a b fr,(Q.pull j).betti_loc,Units.val_one,one_mulVec]

include b fr in
theorem flat_pass {T : Hall} (g : Pass T D) {s t : T.Mark}
    (p : Path.Homotopic.Quotient (T.loc s) (T.loc t)) (v : n → ℚ) :
    a.tr ℚ i (project_path g p) (coord j k ck hh m (g.lift s) v) =
      coord j k ck hh m (g.lift t) ((((Q.pull j).pull g).betti s t p).val *ᵥ v) := by
  have eq : p.map g.pt ≍ project_path g p :=
    (Path.Homotopic.Quotient.cast_heq (g.loc_lift s) (g.loc_lift t) (γ := p.map g.pt)).symm
  rw [flat j k ck hh m a b fr,(Q.pull j).pull_betti g s t p _ eq]

variable {X₁ X₂ : SFT S} {Y₁ Y₂ : SchFT H.A}
    {r : X₁ ⟶ X₂} {s : Y₁ ⟶ Y₂} {p : SFT.Cart u X₁ Y₁} {q : SFT.Cart u X₂ Y₂}
    (comm : p.Comm q r s) (l : Marking H n (pair s) i)

lemma forget_iff (t : D.Mark) (v : n → ℚ) :
    forgetB (f (D.loc t)) ℚ i r
      (coord j _ (Cell.Along.isCart_pairCart comm) hh l t v) = 0 ↔
      forgetB (H.seat (H.loc (j.lift t))) ℚ i s ((l.b (j.lift t)).equivFun.symm v) = 0 := by
  have e := (hh (D.loc t)).trans (congrArg H.seat (j.loc_lift t).symm)
  have k := Cell.Along.comm_inCone _ _ _ _ (Cell.Along.comm_singleCart comm)
  have w := k.pullB ℚ i e ((l.b (j.lift t)).equivFun.symm v)
  refine (congrArg (· = 0) w).to_iff.trans ?_
  exact map_eq_zero_iff ((Cell.Along.singleCart q).pullB ℚ i e) ((Cell.Along.isCart_singleCart q).bijective_pullB ℚ i e).1

end JSP1045.Prym.FaceFrame
#print axioms JSP1045.Prym.FaceFrame.flat_mark
#print axioms JSP1045.Prym.FaceFrame.flat_pass
#print axioms JSP1045.Prym.FaceFrame.forget_iff
