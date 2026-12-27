import JSP1045.PrymNearBasis

/-! Read a marking on a Cartesian family as a marking on the original
geometric fibers by inverting the change of base. -/
noncomputable section
set_option maxHeartbeats 340000
namespace JSP1045.Prym.FaceFrame
open AlgebraicGeometry CategoryTheory Matrix Module
open OAI.NumberTheory.Transcendence Cell PeriodBounds GeometricFamilies MarkedSystems

variable {D H : Hall} {S : Scheme.{0}} {u : Sp H.A ⟶ S}
    {A : Cell (SFT S)} {X : Cell (SchFT H.A)}
    {n : Type} [Fintype n] [DecidableEq n] {i : ℤ}
    {f : C(D.Pt,S.pt ℂ)} (j : Pass D H) (k : Cell.Along X A u) (ck : k.IsCart)
    (hh : ∀ x, u.pt (H.seat (j.pt x)) = f x)
    (m : Marking H n X i) {Q : ArithmeticSystem 2 H n}

include hh in
lemma reverseAt (s : D.Mark) : u.pt (H.seat (H.loc (j.lift s))) = f (D.loc s) :=
  (congrArg (u.pt ∘ H.seat) (j.loc_lift s)).trans (hh _)

def reverseCoord (s : D.Mark) : (n → ℚ) ≃ₗ[ℚ] A.HB (f (D.loc s)) ℚ i :=
  (m.b (j.lift s)).equivFun.symm.trans (ck.pullBEquiv ℚ i (reverseAt j hh s)).symm

lemma reverse_apply (s : D.Mark) (v : n → ℚ) :
    k.pullB ℚ i (reverseAt j hh s) (reverseCoord j k ck hh m s v) =
      (m.b (j.lift s)).equivFun.symm v :=
  (ck.pullBEquiv ℚ i (reverseAt j hh s)).apply_symm_apply _

variable (a : A.Stiff (SFT.anOver S) f) (b : X.Stiff (SFT.anOver _) H.seat)
    (fr : m.DefinesArithmeticTransport Q)

include b fr in
theorem reverseFlat {s t : D.Mark} (p : Path.Homotopic.Quotient (D.loc s) (D.loc t))
    (v : n → ℚ) :
    a.tr ℚ i p (reverseCoord j k ck hh m s v) =
      reverseCoord j k ck hh m t (((Q.pull j).betti s t p).val *ᵥ v) := by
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
    apply (ck.bijective_pullB ℚ i (reverseAt j hh t)).1
    rw [reverse_apply,Q.pull_betti j s t _ (.mk q) qh,← qv,← reverse_apply j k ck hh m s]
    exact k.pullB_trPath ℚ i b a q p (fun r => hh _) _ _ _

variable {X₁ X₂ : SFT S} {Y₁ Y₂ : SchFT H.A}
    {r : X₁ ⟶ X₂} {s : Y₁ ⟶ Y₂} {p : SFT.Cart u Y₁ X₁} {q : SFT.Cart u Y₂ X₂}
    (comm : p.Comm q s r) (l : Marking H n (pair s) i)

lemma reverseForget (t : D.Mark) (v : n → ℚ) :
    forgetB (f (D.loc t)) ℚ i r
      (reverseCoord j _ (Cell.Along.isCart_pairCart comm) hh l t v) = 0 ↔
      forgetB (H.seat (H.loc (j.lift t))) ℚ i s ((l.b (j.lift t)).equivFun.symm v) = 0 := by
  let e := reverseAt j hh t
  have k := Cell.Along.comm_inCone _ _ _ _ (Cell.Along.comm_singleCart comm)
  have w := k.pullB ℚ i e (reverseCoord j _ (Cell.Along.isCart_pairCart comm) hh l t v)
  rw [← reverse_apply j _ (Cell.Along.isCart_pairCart comm) hh l t v]
  refine Iff.trans ?_ (congrArg (· = 0) w.symm).to_iff
  exact (map_eq_zero_iff ((Cell.Along.singleCart q).pullB ℚ i e)
    ((Cell.Along.isCart_singleCart q).bijective_pullB ℚ i e).1).symm

end JSP1045.Prym.FaceFrame
#print axioms JSP1045.Prym.FaceFrame.reverseFlat
#print axioms JSP1045.Prym.FaceFrame.reverseForget
