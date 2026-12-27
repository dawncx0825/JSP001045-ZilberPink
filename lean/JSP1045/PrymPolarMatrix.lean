import JSP1045.PrymPolarFlat
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.ConstantRank
import OAI.NumberTheory.Transcendence.GeometricPeriods.PeriodBase.Bases

/-! Recover the algebraic polarization over the base ring. We use
all complex points to test the determinant of the normalized form. -/
noncomputable section
namespace JSP1045.Prym.Polar
open Matrix OAI.NumberTheory.Transcendence MumfordTate.Spec Groups PeriodBounds.MarkedSystems

variable {p : ℕ} [Fact p.Prime] {H : Hall}
  {n : Type} [DecidableEq n] [Fintype n] {V : Panel p H n}
  {i : ℤ} {B : Matrix n n ℚ} {b : Matrix n n H.A}

structure Algebraic (V : Panel p H n) (i : ℤ) where
  Q : Pairing n
  polar : V.toHodgeSystem.Polar i Q
  sign : Q.Qᵀ = ((-1 : ℂ)^i) • Q.Q
  J : GL n H.A
  c : ℂˣ
  pol (s : H.Mark) : (V.P s).valᵀ * Q.Q * (V.P s).val = c.val • J.val.map (H.eval s)

lemma regular (e : ∀ x, b.map (H.eval x) = pairing V i B x)
    (u : IsUnit (B.map (algebraMap ℚ ℂ))) : IsUnit b := by
  let := GeometricPeriods.Tin.of_prerequisites
  rw [isUnit_iff_isUnit_det,← Ideal.span_singleton_eq_top]
  refine Hall.eval_span fun x => ⟨b.det,rfl,?_⟩
  rw [← isUnit_iff_ne_zero,RingHom.map_det,← isUnit_iff_isUnit_det]
  change IsUnit (b.map (H.eval x))
  rw [e]
  exact ((((isUnit_transpose _).mpr (V.P x).isUnit).mul u).mul (V.P x).isUnit).smul
    (tatePeriodUnit ^ (-i))

theorem algebraic (pureW : ∀ x r, (V.fiber x).W r = if i ≤ r then ⊤ else ⊥)
    (e : ∀ x, b.map (H.eval x) = pairing V i B x) (pp : ∀ x, Preserves V i B x)
    (L : ℕ) (lo : ∀ x, (V.fiber x).F (-L) = ⊤) (hi : ∀ x, (V.fiber x).F (L + 1) = ⊥) :
    Nonempty (Algebraic V i) := by
  have g := glow pureW e pp
  obtain ⟨Q,_,eq,polar⟩ := g.exists_polar L lo hi
  let a := Units.mk0 (Complex.I ^ (-i)) (zpow_ne_zero _ Complex.I_ne_zero)
  let u := regular e g.isUnit
  refine ⟨Q,polar,?_,u.unit,a * (tatePeriodUnit ^ (-i))⁻¹,?_⟩
  · rw [eq,transpose_smul,g.symmetry,smul_comm]
  · intro s
    change _ = (Complex.I ^ (-i) * ((tatePeriodUnit ^ (-i))⁻¹).val) • b.map (H.eval s)
    rw [e,pairing,smul_smul,mul_assoc (Complex.I ^ (-i)),Units.inv_mul,mul_one,eq,Matrix.mul_smul,Matrix.smul_mul]

end JSP1045.Prym.Polar
#print axioms JSP1045.Prym.Polar.algebraic
