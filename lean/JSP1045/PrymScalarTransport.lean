import JSP1045.PrymReturnPath
import JSP1045.PrymShear
import JSP1045.PrymTwoTransitive

/-! Arithmetic comparison at an injective point. If the marked
analytic transports agree, the ratio of the two arithmetic actions
centralizes every analytic loop. Apply this to a system with a
moving finite set of nodes. -/
noncomputable section
namespace JSP1045.Prym
open Matrix OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems

private lemma cancel_return {G : Type*} [Group G] {x y a : G}
    (h : x * (a⁻¹ * (x⁻¹ * a)) = y * (a⁻¹ * (y⁻¹ * a))) : Commute (y⁻¹ * x) a := by
  apply Commute.inv_right_iff.mp
  have e := congrArg (fun t => y⁻¹ * (t * a⁻¹) * x) h
  simpa [Commute,SemiconjBy,mul_assoc] using e

variable {p : ℕ} [Fact p.Prime] {n : Type} [DecidableEq n] [Fintype n]
    {H : Hall} (X Y : ArithmeticSystem p H n) {s : H.Mark}
local notation "Loops" => Path.Homotopic.Quotient

def defect (s : H.Mark) (r : H.Route (H.loc s) (H.loc s)) : GL n ℚ_[p] :=
  (Y.tr s s r)⁻¹ * X.tr s s r

theorem commute_defect (inj : Function.Injective (H.eval s))
    (betti : ∀ q, X.betti s s q = Y.betti s s q)
    (r : H.Route (H.loc s) (H.loc s)) (q : Loops (H.loc s) (H.loc s)) :
    Commute (defect X Y s r) (X.tr s s (H.sail q)) := by
  have eq (q) : X.tr s s (H.sail q) = Y.tr s s (H.sail q) := by
    rw [← X.map_betti,← Y.map_betti,betti]
  have closed := isClosed_eq (X.continuous_tr s s) (Y.continuous_tr s s)
  have sub : Set.range (H.sail (x := H.loc s) (y := H.loc s)) ⊆
      {u | X.tr s s u = Y.tr s s u} := by
    rintro _ ⟨a,rfl⟩
    exact eq a
  have h := closure_minimal sub closed (commutator (H := H) (x := H.loc s) inj r q)
  simp only [Set.mem_ofPred_eq,X.tr_trans s s s,Y.tr_trans s s s,
    X.tr_symm,Y.tr_symm,← eq] at h
  exact cancel_return h

def sailAction (s : H.Mark) (q : Loops (H.loc s) (H.loc s)) :
    (n → ℚ_[p]) ≃ₗ[ℚ_[p]] (n → ℚ_[p]) :=
  let U := X.tr s s (H.sail q)
  LinearEquiv.ofBijective U.val.mulVecLin
    ⟨mulVec_injective_iff_isUnit.mpr U.isUnit,mulVec_surjective_iff_isUnit.mpr U.isUnit⟩

theorem scalar_arithmetic (inj : Function.Injective (H.eval s))
    (betti : ∀ q, X.betti s s q = Y.betti s s q)
    (sc : Scalars ℚ_[p] (sailAction X s)) (r : H.Route (H.loc s) (H.loc s)) :
    ∃ c : ℚ_[p], (X.tr s s r).val = c • (Y.tr s s r).val := by
  let D := defect X Y s r
  have eq (q) (v : n → ℚ_[p]) :
      D.val.mulVecLin (sailAction X s q v) = sailAction X s q (D.val.mulVecLin v) := by
    change D.val *ᵥ ((X.tr s s (H.sail q)).val *ᵥ v) = (X.tr s s (H.sail q)).val *ᵥ (D.val *ᵥ v)
    rw [mulVec_mulVec,mulVec_mulVec,← Units.val_mul,← Units.val_mul,
      (commute_defect X Y inj betti r q).eq]
  obtain ⟨c,hc⟩ := sc D.val.mulVecLin eq
  have d : D.val = c • (1 : Matrix n n ℚ_[p]) := by
    apply Matrix.mulVec_injective
    funext v
    rw [Matrix.smul_mulVec,one_mulVec]
    exact hc v
  have e : Y.tr s s r * D = X.tr s s r := mul_inv_cancel_left _ _
  exact ⟨c,by rw [← e,Units.val_mul,d,Matrix.mul_smul,Matrix.mul_one]⟩

end JSP1045.Prym
#print axioms JSP1045.Prym.scalar_arithmetic
