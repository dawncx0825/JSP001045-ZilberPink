import JSP1045.PrymDivLogModel

/-! Clear a rational column once, before choosing a vertical slice.
The denominator also tests the residual determinant of the log frame. -/
noncomputable section
set_option maxHeartbeats 180000
namespace JSP1045.Prym.Lattice.Chart.Model
open Matrix
open OAI.NumberTheory.Transcendence OAI.AlgebraicGeometry.ZilberPink
open PeriodBounds MarkedSystems Coefficients FlagGeneration.LogLattice Jacobi
variable {S : Hall} {n : Type} [DecidableEq n] [Fintype n]
    {b : CurveInduction S} {V : Coeff (H b) n} (M : Model b V)

lemma denominator (z : n → (H b).A) (d : (H b).A) (nd : d ≠ 0) :
    ∃ (u : n → b.Y.A) (e : b.Y.A), e ≠ 0 ∧
      ∀ x : (H b).Mark,
        let σ := (H b).eval x
        let φ := σ.comp b.star.loc.ψ
        φ e ≠ 0 →
          σ d ≠ 0 ∧
          M.period x *ᵥ ((φ e)⁻¹ • (φ ∘ u)) =
          (V.P x).val *ᵥ ((σ d)⁻¹ • (σ ∘ z)) := by
  let := b.star.loc.ψ.toAlgebra
  have := b.star.inlet.away
  obtain ⟨⟨_,k,rfl⟩,h⟩ := IsLocalization.exist_integer_multiples_of_finite
    (Submonoid.powers b.t) (fun i : Option n => i.elim d z)
  choose w hw using h
  have a (i : Option n) : b.star.loc.ψ (w i) = b.star.loc.ψ (b.t^k) * i.elim d z :=
    (hw i).trans (Algebra.smul_def _ _)
  let Z : n → b.Y.A := w ∘ some
  let E := w none
  have te : b.t ≠ 0 :=
    fun h => b.star.inlet.unit.ne_zero ((congrArg b.star.loc.ψ h).trans (map_zero _))
  have ne : E ≠ 0 := by
    intro q
    have g : b.star.loc.ψ (b.t ^ k) * d = 0 := (a none).symm.trans (by change b.star.loc.ψ E = 0; rw [q,map_zero])
    rw [map_pow] at g
    exact mul_ne_zero (pow_ne_zero _ b.star.inlet.unit.ne_zero) nd g
  have dt : M.L.D.det ≠ 0 := by
    rw [M.L.det]
    exact mul_ne_zero (pow_ne_zero _ te) (fun h => M.L.nz ((congrArg M.σ h).trans (map_zero _)))
  let u := (b.t ^ M.L.m) • (M.L.D.adjugate *ᵥ Z)
  have hu : M.L.D *ᵥ u = (b.t ^ M.L.m) • (M.L.D.det • Z) := by
    unfold u
    rw [mulVec_smul,mulVec_mulVec,mul_adjugate,smul_mulVec,one_mulVec]
  refine ⟨u,M.L.D.det * E,mul_ne_zero dt ne,?_⟩
  intro x σ φ he
  rw [map_mul] at he
  have he' : φ E = φ (b.t^k) * σ d := (congrArg σ (a none)).trans (map_mul σ _ _)
  have nz := right_ne_zero_of_mul he
  rw [he'] at nz
  have ez : φ ∘ Z = φ (b.t^k) • (σ ∘ z) := by
    funext i
    exact (congrArg σ (a (some i))).trans (map_mul σ _ _)
  have eu : M.L.D.map φ *ᵥ (φ ∘ u) =
      φ b.t ^ M.L.m • (φ M.L.D.det • (φ (b.t^k) • (σ ∘ z))) := by
    rw [← funext (φ.map_mulVec M.L.D u),hu,← ez]
    funext i
    change φ (b.t ^ M.L.m * (M.L.D.det * Z i)) = _ * (_ * φ (Z i))
    rw [map_mul,map_pow,map_mul]
  have nt : φ b.t ≠ 0 := (b.star.inlet.unit.map σ).ne_zero
  refine ⟨right_ne_zero_of_mul nz,?_⟩
  change ((φ b.t ^ M.L.m)⁻¹ • ((V.P x).val * M.L.D.map φ)) *ᵥ _ = _
  rw [smul_mulVec,← mulVec_mulVec,mulVec_smul,eu,map_mul,he']
  simp only [mulVec_smul,← mul_smul]
  apply congrArg (fun a : ℂ => a • ((V.P x).val *ᵥ (σ ∘ z)))
  field_simp [left_ne_zero_of_mul he,left_ne_zero_of_mul nz,right_ne_zero_of_mul nz]

end JSP1045.Prym.Lattice.Chart.Model
#print axioms JSP1045.Prym.Lattice.Chart.Model.denominator
