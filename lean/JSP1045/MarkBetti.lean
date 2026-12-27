import JSP1045.BettiFrame
import Mathlib.RingTheory.TensorProduct.IsBaseChangePi

/-! The integral Betti lattice of the marked one-motive in period coordinates.
We use the negative of the integer label as the extra coordinate so that
the marked period map sends an integral class to its actual logarithm. -/

noncomputable section
namespace JSP1045.BettiFrame

open AlgebraicGeometry Module Matrix
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Groups
open HomologyPeriods
open scoped TensorProduct

attribute [local instance] expTheory

variable {G : AGp (Sp ℂ)} (d : G.SemiData) {x : G.ratPt} {u : LieG G}
  (hu : G.exp q u = x)

def label (x : G.ratPt) : (Fin 1 → ℤ) →+ G.ratPt where
  toFun a := a 0 • x
  map_zero' := zero_smul _ _
  map_add' a b := add_zsmul x (a 0) (b 0)

abbrev MarkLat (_d : G.SemiData) (x : G.ratPt) := G.Lambda (label x) q

theorem markLat_eq : MarkLat d x = (marked d x).Lat q := rfl

include hu in
theorem residual_mem (a : MarkLat d x) :
    a.log - (a.u 0) • u ∈ G.lattice q := by
  rw [AGp.mem_lattice, map_sub, map_zsmul, hu, sub_eq_zero]
  have h := a.exp_log
  rw [AGp.ratMap_id] at h
  exact h

def splitLat : MarkLat d x ≃ₗ[ℤ] ℤ × G.lattice q where
  toFun a := (-a.u 0, ⟨a.log - a.u 0 • u, residual_mem d hu a⟩)
  invFun b := ⟨b.2.val + (-b.1) • u, fun _ => -b.1, by
    change G.exp q _ = G.ratMap q ((-b.1) • x)
    rw [AGp.ratMap_id, map_add, map_zsmul, hu,
      AGp.mem_lattice.mp b.2.property, zero_add]⟩
  left_inv a := by
    apply AGp.Lambda.ext
    · simp
    · funext i
      rw [Subsingleton.elim i 0]
      simp
  right_inv b := by
    apply Prod.ext
    · simp
    · apply Subtype.ext
      simp
  map_add' a b := by
    apply Prod.ext
    · simp [add_comm]
    · apply Subtype.ext
      simp only [AGp.Lambda.log_add, AGp.Lambda.u_add, Pi.add_apply, Prod.snd_add,
        Submodule.coe_add, add_smul]
      abel
  map_smul' r a := by
    apply Prod.ext
    · simp
    · apply Subtype.ext
      simp [smul_sub, smul_smul]

def rationalLat :
    (ℚ ⊗[ℤ] MarkLat d x) ≃ₗ[ℚ] (Option (Index G) → ℚ) :=
  let h := IsBaseChange.comp_equiv (splitLat d hu) _
    (IsBaseChange.prodMap _ _ (IsBaseChange.linearMap ℤ ℚ) (G.incQ_baseChange q))
  h.equiv.trans (((LinearEquiv.refl ℚ ℚ).prodCongr (basis G).equivFun).trans
    (LinearEquiv.piOptionEquivProd ℚ (M := fun _ : Option (Index G) => ℚ)).symm)

def markVec : MarkLat d x →ₗ[ℤ] (Option (Index G) → ℂ) :=
  let f := (rationalLat d hu).toLinearMap.restrictScalars ℤ ∘ₗ TensorProduct.mk _ _ _ 1
  let c := LinearMap.piMap (fun _ : Option (Index G) => Algebra.linearMap ℚ ℂ)
  c.restrictScalars ℤ ∘ₗ f

theorem markVec_baseChange : IsBaseChange ℂ (markVec d hu) := by
  let f := (rationalLat d hu).toLinearMap.restrictScalars ℤ ∘ₗ TensorProduct.mk _ _ _ 1
  have h : IsBaseChange ℚ f := .of_equiv (rationalLat d hu) (fun _ => rfl)
  exact h.comp (IsBaseChange.pi _ (fun _ : Option (Index G) => IsBaseChange.linearMap ℚ ℂ))

theorem rationalLat_tmul (a : MarkLat d x) :
    rationalLat d hu (1 ⊗ₜ a) =
      (LinearEquiv.piOptionEquivProd ℚ (M := fun _ : Option (Index G) => ℚ)).symm
        ((-a.u 0 : ℤ), (basis G).equivFun (G.incQ q (splitLat d hu a).2)) := by
  simp only [rationalLat, LinearEquiv.trans_apply, IsBaseChange.equiv_tmul, one_smul]
  rfl

theorem markVec_none (a : MarkLat d x) : markVec d hu a none = -(a.u 0 : ℂ) := by
  change ((rationalLat d hu (1 ⊗ₜ a) none : ℚ) : ℂ) = _
  rw [rationalLat_tmul]
  change (((-a.u 0 : ℤ) : ℚ) : ℂ) = _
  simp

theorem markVec_some (a : MarkLat d x) :
    (fun i => markVec d hu a (some i)) = coord (G.incQ q (splitLat d hu a).2) := by
  funext i
  change ((rationalLat d hu (1 ⊗ₜ a) (some i) : ℚ) : ℂ) = _
  rw [rationalLat_tmul]
  rfl

theorem markVec_log (a : MarkLat d x) :
    markedTheta (data d).homology.projPeriod pr u (markVec d hu a) = a.log := by
  change period G (fun i => markVec d hu a (some i)) - markVec d hu a none • u = _
  rw [markVec_some, period_coord, markVec_none]
  change a.log - a.u 0 • u - _ = _
  rw [neg_smul, Int.cast_smul_eq_zsmul, sub_neg_eq_add, sub_add_cancel]

theorem markVec_incl (v : G.lattice q) :
    markVec d hu (AGp.Lambda.incl G (label x) q v) = incl (coord (G.incQ q v)) := by
  have h : (splitLat d hu (AGp.Lambda.incl G (label x) q v)).2 = v := by
    apply Subtype.ext
    change v.val - (0 : ℤ) • u = v.val
    simp
  funext i
  cases i with
  | none => rw [markVec_none]; simp [incl]
  | some i =>
    have a := markVec_some d hu (AGp.Lambda.incl G (label x) q v)
    rw [h] at a
    exact congrFun a i

variable {w : Option (Index G) → ℂ}

/-- Vanishing against the toric cycles suffices on the weight -2 part. -/
theorem weight_two_annihilator
    (hw : ∀ v : MarkLat d x, v.u = 0 → d.p.d q v.log = 0 → markVec d hu v ⬝ᵥ w = 0)
    {z} (hz : z ∈ ((data d).homology.markedMHS u).W (-2)) : z ⬝ᵥ w = 0 := by
  change z ∈ (betti (d.p.d q).ker).map incl at hz
  obtain ⟨v,hv,rfl⟩ := hz
  induction hv using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨a,ha,rfl⟩ := ha
    rw [← markVec_incl d hu]
    exact hw _ rfl ha
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, add_dotProduct, ha, hb, add_zero]
  | smul r a _ ha => rw [map_smul, smul_dotProduct, ha, smul_zero]

/-- Vanishing against the unmarked cycles suffices on the weight -1 part. -/
theorem weight_one_annihilator
    (hw : ∀ v : MarkLat d x, v.u = 0 → markVec d hu v ⬝ᵥ w = 0)
    {z} (hz : z ∈ ((data d).homology.markedMHS u).W (-1)) : z ⬝ᵥ w = 0 := by
  let b : MarkLat d x := ⟨u, fun _ => 1, by
    change G.exp q u = G.ratMap q ((1 : ℤ) • x)
    rw [AGp.ratMap_id, one_smul, hu]⟩
  have eq (v : Option (Index G) → ℂ) :
      v ⬝ᵥ w = -v none * (markVec d hu b ⬝ᵥ w) := by
    induction v using (markVec_baseChange d hu).inductionOn with
    | tmul a =>
      have ha : (a - a.u 0 • b).u = 0 := by
        funext i
        rw [Subsingleton.elim i 0, AGp.Lambda.u_sub, AGp.Lambda.u_zsmul]
        change a.u 0 - a.u 0 • (1 : ℤ) = 0
        simp
      have hb := hw _ ha
      rw [map_sub, map_zsmul, sub_dotProduct, smul_dotProduct, sub_eq_zero] at hb
      rw [markVec_none, neg_neg, hb, ← Int.cast_smul_eq_zsmul ℂ, smul_eq_mul]
    | add a b ha hb => rw [add_dotProduct, ha, hb, Pi.add_apply, neg_add, add_mul]
    | smul r a ha => rw [smul_dotProduct, ha, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring
  rw [markedMHS_W_neg_one] at hz
  have h : z none = 0 := LinearMap.mem_ker.mp hz
  rw [eq, h, neg_zero, zero_mul]

/-- Evaluation of a Hodge form factors through the logarithm on the full lattice. -/
theorem hodge_annihilator (f : Dual ℂ (LieG G))
    (hf : ∀ a : MarkLat d x, markVec d hu a ⬝ᵥ w = f a.log)
    {z} (hz : z ∈ ((data d).homology.markedMHS u).F 0) : z ⬝ᵥ w = 0 := by
  have eq (v : Option (Index G) → ℂ) :
      v ⬝ᵥ w = f (markedTheta (data d).homology.projPeriod pr u v) := by
    induction v using (markVec_baseChange d hu).inductionOn with
    | tmul a => rw [hf, markVec_log]
    | add a b ha hb => rw [add_dotProduct, ha, hb, map_add, map_add]
    | smul r a ha => rw [smul_dotProduct, ha, map_smul, map_smul]
  rw [markedMHS_F_zero] at hz
  rw [eq, LinearMap.mem_ker.mp hz, map_zero]

end JSP1045.BettiFrame

#print axioms JSP1045.BettiFrame.rationalLat
#print axioms JSP1045.BettiFrame.markVec_log
#print axioms JSP1045.BettiFrame.weight_two_annihilator
#print axioms JSP1045.BettiFrame.weight_one_annihilator
#print axioms JSP1045.BettiFrame.hodge_annihilator
