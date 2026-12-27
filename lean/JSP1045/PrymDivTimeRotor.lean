import JSP1045.PrymDivTimeEdge

/-! Rotate a ray of the one-variable clock in a disk avoiding ±1.
The angular family extends continuously to the central point. -/
noncomputable section
namespace JSP1045.Prym.Cusp
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Tangent Transport
open scoped unitInterval

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
variable {B : BoundaryPair E Empty}

structure Rotor {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] (B : BoundaryPair E Empty) where
  poly : B.poly = MvPolynomial.X none ^ 2 - 1
  x : B.D.A →+* ℂ
  u : B.U.A →+* ℂ
  a : Ray B.A
  runs : B.edge.Runs a x u
  coeff (i k) : a.point i (algebraMap E B.A k) = algebraMap E ℂ k
  small (i) : ‖a.point i B.edge.t‖ < 1

namespace Rotor
variable (R : Rotor B)

def t (s i : I) := R.a.point i B.edge.t * Puiseux.q (s:ℝ)

lemma ne (s i : I) : R.t s i ≠ 0 ↔ R.a.point i B.edge.t ≠ 0 := by
  simp [t,Puiseux.q_ne]

lemma good (s i : I) : (fun _ => R.t s i) ∈ B.good := by
  change MvPolynomial.aeval (R := E) (fun _ => R.t s i) B.poly ≠ 0
  rw [R.poly,map_sub,map_pow,map_one,MvPolynomial.aeval_X,sub_ne_zero]
  have h : ‖R.t s i‖ < 1 := by simpa [t,norm_mul,Puiseux.norm_q] using R.small i
  intro eq
  have k : ‖R.t s i ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) h (by decide)
  simpa [eq] using k

def point (s i : I) := B.point _ (R.good s i)

lemma read_t (s i : I) : R.point s i B.edge.t = R.t s i :=
  congrFun (B.coord_point _ (R.good s i)) none

lemma cont : Continuous (fun p : I × I => R.point p.1 p.2) := by
  apply B.continuous_of_coord
  simp only [point,B.coord_point]
  exact continuous_pi fun _ => ((continuous_points.mp R.runs.cont B.edge.t).comp
    continuous_snd).mul (Puiseux.continuous_q.comp
      (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)))

def spin (s : I) : Ray B.A :=
  ⟨fun i => (R.point s i).toRingHom,fun i => R.a.z i + (s:ℝ)⟩

lemma spin_eq (s i : I) (h : R.t s i = R.a.point i B.edge.t) :
    (R.spin s).point i = R.a.point i := by
  refine B.ext_ring (fun k => ((R.point s i).commutes k).trans (R.coeff i k).symm) ?_
  rintro (_|k)
  · exact (R.read_t s i).trans h
  exact k.elim

lemma start (s : I) : (R.spin s).point 0 = R.x.comp B.edge.base := by
  refine (R.spin_eq s 0 ?_).trans R.runs.start
  rw [t,R.runs.start,RingHom.comp_apply,B.edge.zero,map_zero,zero_mul]

lemma begin_eq : R.spin 0 = R.a := by
  apply Ray.ext
  · funext i
    exact R.spin_eq _ _ (by simp [t,Puiseux.q])
  · funext i
    change R.a.z i + ((0:I):ℝ) = _
    simp

lemma end_eq : R.spin 1 = R.a.turn 1 := by
  apply Ray.ext
  · funext i
    exact R.spin_eq _ _ (by simp [t,show Puiseux.q 1 = 1 by simpa using q_int 1])
  · funext i
    change R.a.z i + ((1:I):ℝ) = R.a.z i + ((1:ℤ):ℂ)
    simp

lemma family : B.edge.Family R.spin := by
  refine ⟨(forget B.H).continuous.comp R.cont,?_⟩
  refine (R.runs.arg.comp continuous_snd.continuousOn ?_).add
    (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).continuousOn
  intro p hp
  change R.point p.1 p.2 B.edge.t ≠ 0 at hp
  rw [R.read_t,R.ne] at hp
  exact hp

end Rotor
end JSP1045.Prym.Cusp
#print axioms JSP1045.Prym.Cusp.Rotor.family
