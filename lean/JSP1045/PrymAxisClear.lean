import JSP1045.PrymAxisTaylor
import JSP1045.PrymAxisHorizontal

/-! Clear all horizontal components by one power of time, then
specialize their joint linear combination on a test plot. -/
noncomputable section
set_option maxHeartbeats 380000
namespace JSP1045.Prym.Disk
open Matrix OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Transport
open Lattice.Chart Coordinates Filter _root_.Topology KaehlerDifferential
variable {S J : Hall} {b : CurveInduction S} [Fintype b.ι]
    {o : Hom J b.Y.H} {r : J.Mark → ℝ}
    {n : Type} [DecidableEq n] [Fintype n] {V : Coeff (H b) n}
    (A : Axes b o r)

def Cleared (b : CurveInduction S) (V : Coeff (H b) n) (k : ℕ)
    (U : n → n → b.ι → b.Y.A) : Prop :=
  ∀ i j l, b.star.loc.ψ (U i j l) = t b ^ k * (star b).dx.coord (some l) (V.omega i j)

lemma clear_side (b : CurveInduction S) (V : Coeff (H b) n) :
    ∃ k U, Cleared b V k U := by
  let := b.star.loc.ψ.toAlgebra
  have := b.star.inlet.away
  obtain ⟨⟨_,k,rfl⟩,h⟩ := IsLocalization.exist_integer_multiples_of_finite
    (Submonoid.powers b.t) (fun i : n × n × b.ι =>
      (star b).dx.coord (some i.2.2) (V.omega i.1 i.2.1))
  choose U hu using h
  refine ⟨k,fun i j l => U (i,j,l),fun i j l => ?_⟩
  change b.star.loc.ψ (U (i,j,l)) = b.star.loc.ψ b.t ^ k * (star b).dx.coord (some l) (V.omega i j)
  rw [← map_pow]
  exact (hu (i,j,l)).trans (Algebra.smul_def _ _)

def weights (b : CurveInduction S) (o : Hom J b.Y.H) (g : Plot J) (l : b.ι) :=
  g.hit (D ℚ J.A (o.ψ (b.ξ l)))

def forms (b : CurveInduction S) [Fintype b.ι] (o : Hom J b.Y.H) (k : ℕ)
    (U : n → n → b.ι → b.Y.A) : Matrix n n Ω[J.A⁄ℚ] :=
  Matrix.of fun i j => ∑ l, o.ψ (coefficient b k (U i j l)) • D ℚ J.A (o.ψ (b.ξ l))

lemma Axes.cleared {k U} (h : Cleared b V k U) (g : Plot J)
    {z : ℂ} (hz : ‖Puiseux.q z‖ < r (g.pt 0)) (i j : n) :
    (A.side g.glass hz).tangentAt rfl 1 (V.omega i j) =
    numer b (o.pt (J.loc (g.pt 0))) (weights b o g) (U i j) (Puiseux.q z) / (Puiseux.q z)^k := by
  rw [A.side_tangent g hz,eq_div_iff (pow_ne_zero _ (Puiseux.q_ne _)),Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  have q : (H b).eval (A.a (g.pt 0) z) (t b) = Puiseux.q z :=
    (A.fibre _ hz).2.1.trans (congrFun q_same z).symm
  rw [← (A.lift _ _ hz).2]
  change weights b o g l * _ * _ = _ * (H b).eval (A.a (g.pt 0) z) (b.star.loc.ψ (U i j l))
  rw [h i j l,map_mul,map_pow,q]
  ring

lemma form_eq {k : ℕ} {U : n → n → b.ι → b.Y.A} (g : Plot J) (i j : n) {c : ℂ} (z : o.ψ b.t = 0)
    (h : Tendsto (fun w => numer b (o.pt (J.loc (g.pt 0))) (weights b o g)
      (U i j) w / w^k) (𝓝[≠] 0) (𝓝 c)) :
    (forms b o k U).map g.hit i j = c := by
  have t : o.pt (J.loc (g.pt 0)) b.t = 0 := by change J.loc _ (o.ψ b.t) = 0;rw [z,map_zero]
  refine Eq.trans ?_ (specialize t (weights b o g) k (U i j) h)
  simp only [forms,Matrix.map_apply,Matrix.of_apply,map_sum,LinearMap.map_smulₛₗ,smul_eq_mul]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

end JSP1045.Prym.Disk
#print axioms JSP1045.Prym.Disk.Axes.cleared
#print axioms JSP1045.Prym.Disk.form_eq
