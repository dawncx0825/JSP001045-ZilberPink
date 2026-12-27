import JSP1045.MarkWeightTest
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.Basic.Frames

/-! The triangular Frobenius test is independent of a panel's chosen
weight coordinates. It is functorial for sums, duals, tensors and
simultaneous changes of Betti basis. -/
noncomputable section
namespace JSP1045.FrobWeight

open Matrix
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags FlagInterpolation
open OAI.AlgebraicGeometry.ZilberPink Period FlagGeneration

variable {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {M : MHS n} {N : MHS m} {C F : GL n ℂ} {D G : GL m ℂ}
    {w : n → ℤ} {v : m → ℤ} {q : ℝ}

def BasisFor (M : MHS n) (C : GL n ℂ) (w : n → ℤ) : Prop :=
  (fun j => M.W (-j)) = framed C.val (-w)

lemma BasisFor.step (a : ℤ) : BasisFor (MHS.step n a) 1 (fun _ => a+a) := by
  funext j
  rw [step_W_std,neg_neg]
  ext z
  rw [mem_framed,Units.val_one,mem_std]
  simp only [one_mulVec,exists_eq_right]
  rfl

lemma BasisFor.dual (h : BasisFor M C w) : BasisFor M.dual (glDual C) (-w) := by
  unfold BasisFor at *
  rw [← dual_framed,← h]
  funext j
  change dotPerp (M.W (-1 - -j)) = dotPerp (M.W (-(1-j)))
  rw [show -1 - -j = -(1-j) by omega]

lemma BasisFor.sum (h : BasisFor M C w) (k : BasisFor N D v) :
    BasisFor (M.sum N) (glSum (C,D)) (Sum.elim w v) := by
  unfold BasisFor at *
  have e : -Sum.elim w v = Sum.elim (-w) (-v) := funext fun i => by cases i <;> rfl
  rw [e,← plus_framed,← h,← k]
  rfl

lemma BasisFor.tens (h : BasisFor M C w) (k : BasisFor N D v) :
    BasisFor (M.tens N) (glTens (C,D)) (fun i => w i.1 + v i.2) := by
  unfold BasisFor at *
  have e : -(fun i : n × m => w i.1 + v i.2) = (fun i => (-w) i.1 + (-v) i.2) := by
    funext i; simp only [Pi.neg_apply]; omega
  rw [e,← tensor_framed,← h,← k]
  funext j
  change convSub vecTensor M.W N.W (-j) =
    convSub vecTensor (fun a => M.W (-a)) (fun b => N.W (-b)) j
  refine le_antisymm (convSub_le fun a b e => ?_) (convSub_le fun a b e => ?_)
  · simpa only [neg_neg] using (le_convSub vecTensor (fun k => M.W (-k))
      (fun k => N.W (-k)) (show (-a) + (-b) = j by omega))
  · exact le_convSub (i := -a) (j := -b) (k := -j) vecTensor M.W N.W (show (-a) + (-b) = -j by omega)

lemma BasisFor.expr (h : BasisFor M C w) (e : TensorExpr) :
    BasisFor (M.eval e) (e.eval C) (wt e w) := by
  induction e with
  | x => exact h
  | one => exact BasisFor.step 0
  | plus e f a b => exact a.sum b
  | tens e f a b => exact a.tens b
  | dual e a => exact a.dual

def Frobenius (q : ℝ) (M : MHS n) (F : GL n ℂ) : Prop :=
  ∃ (C : GL n ℂ) (w t : n → ℤ), BasisFor M C w ∧
    Upper w t (C⁻¹ * F * C).val ∧ Weil q w (C⁻¹ * F * C).val

lemma Frobenius.fixed (hq : 1 < q) (h : Frobenius q M F) (e : TensorExpr)
    {x : e.idx n → ℂ} (fix : (e.eval F).val *ᵥ x = x) : x ∈ (M.eval e).W 0 := by
  obtain ⟨C,w,t,b,ht,hw⟩ := h
  obtain ⟨tri,wg⟩ := expression (ne_of_gt (zero_lt_one.trans hq)) ht hw e
  have e0 := congrFun (b.expr e) 0
  change (M.eval e).W (-0) = _ at e0
  rw [neg_zero] at e0
  rw [e0,mem_framed_iff]
  intro i hi
  have pos : 0 < wt e w i := by rw [Pi.neg_apply] at hi; omega
  refine fixed_zero hq tri wg ?_ i pos
  rw [map_mul,map_mul,map_inv,Units.val_mul,Units.val_mul,← mulVec_mulVec,← mulVec_mulVec,
    mulVec_mulVec (M := (e.eval C).val), Units.mul_inv,one_mulVec,fix]

lemma Frobenius.dual (hq : q ≠ 0) (h : Frobenius q M F) :
    Frobenius q M.dual (glDual F) := by
  obtain ⟨C,w,t,b,u,k⟩ := h
  refine ⟨glDual C,-w,-t,b.dual,?_⟩
  rw [← map_inv,← map_mul,← map_mul]
  exact FrobWeight.dual hq u k

lemma Frobenius.sum (h : Frobenius q M F) (k : Frobenius q N G) :
    Frobenius q (M.sum N) (glSum (F,G)) := by
  obtain ⟨C,w,t,b,l,r⟩ := h
  obtain ⟨D,v,u,c,s,p⟩ := k
  refine ⟨glSum (C,D),Sum.elim w v,Sum.elim t u,b.sum c,?_⟩
  rw [← map_inv,← map_mul,← map_mul]
  exact ⟨l.sum s,r.sum p⟩

end JSP1045.FrobWeight
#print axioms JSP1045.FrobWeight.Frobenius.fixed
