import JSP1045.PrymDivFactorLoop
import JSP1045.PrymScalarTransport

/-! A projectively equivariant map, exactly equivariant along geometric
paths, becomes equivariant on arithmetic routes after a scalar twist. -/
noncomputable section
namespace JSP1045.Prym
open Matrix OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
local notation "K" => ℚ_[2]
local notation "Loops" => Path.Homotopic.Quotient

variable {H : Hall} {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (X : ArithmeticSystem 2 H m) (Y : ArithmeticSystem 2 H n) (s : H.Mark)

theorem factor_match (β : Matrix m n K) (nz : β ≠ 0)
    (geom : ∀ q : Loops (H.loc s) (H.loc s),
      (X.tr s s (H.sail q)).val * β = β * (Y.tr s s (H.sail q)).val)
    (proj : ∀ r, ∃ c : K, (X.tr s s r).val * β = c • (β * (Y.tr s s r).val)) :
    ∃ D : Factor H, ∀ r, (X.tr s s r).val * β = β * ((D.system Y).tr s s r).val := by
  obtain ⟨i,j,hij⟩ : ∃ i j, β i j ≠ 0 := by
    by_contra! h
    exact nz (Matrix.ext h)
  let d (r : H.Route (H.loc s) (H.loc s)) :=
    ((X.tr s s r).val * β * (Y.tr s s r)⁻¹.val) i j / β i j
  have recov (r) (c : K) (e : (X.tr s s r).val * β = c • (β * (Y.tr s s r).val)) :
      d r = c := by
    unfold d
    rw [e,Matrix.smul_mul,Matrix.mul_assoc,Units.mul_inv,Matrix.mul_one,
      Matrix.smul_apply,smul_eq_mul,mul_div_cancel_right₀ _ hij]
  have eq (r) : (X.tr s s r).val * β = d r • (β * (Y.tr s s r).val) := by
    obtain ⟨c,e⟩ := proj r
    rw [recov r c e,e]
  have sail (q : Loops (H.loc s) (H.loc s)) : d (H.sail q) = 1 :=
    recov _ _ (by rw [one_smul,geom])
  let ρ : H.Route (H.loc s) (H.loc s) →* K := {
    toFun := d
    map_one' := by simpa using! sail (.refl _)
    map_mul' := fun r t => by
      apply recov
      rw [Site.FPath.mul_def,X.tr_trans s s s,Y.tr_trans s s s,
        Units.val_mul,Units.val_mul,Matrix.mul_assoc,eq t,Matrix.mul_smul,
        ← Matrix.mul_assoc,eq r,Matrix.smul_mul,Matrix.mul_assoc,
        smul_smul,mul_comm (d t)]
  }
  have hc : Continuous ρ := by
    have hx := (Units.continuous_iff.mp (X.continuous_tr s s)).1
    have hy := (Units.continuous_iff.mp (Y.continuous_tr s s)).2
    exact (((hx.matrix_mul (continuous_const (y := β))).matrix_mul hy).matrix_elem i j).div_const _
  obtain ⟨D,e⟩ := Factor.of_loop (H := H) (H.loc s) ρ hc sail
  exact ⟨D,fun r => by rw [D.system_val,e,Matrix.mul_smul]; exact eq r⟩

end JSP1045.Prym
#print axioms JSP1045.Prym.factor_match
