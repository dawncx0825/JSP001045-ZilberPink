import JSP1045.PrymDivAxisFrame
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.Moderate

/-! Vertical connection of a good coefficient on the punctured chart. -/
noncomputable section
set_option maxHeartbeats 195000
namespace JSP1045.Prym.Lattice
open Matrix Filter Topology KaehlerDifferential
open OAI.NumberTheory.Transcendence OAI.AlgebraicGeometry.ZilberPink
open PeriodBounds MarkedSystems Coefficients FlagGeneration.LogLattice Transport Jacobi
open scoped Matrix.Norms.Operator

variable {S : Hall} {n : Type} [DecidableEq n] [Fintype n]

namespace Chart
variable (b : CurveInduction S)

abbrev H := b.star.U.H
abbrev Y := b.Y.H
abbrev ξ := b.star.loc.ψ ∘ b.ξ
abbrev t := b.star.loc.ψ b.t

def base : Frame (H := Y b) b.ξ b.t := by
  let := Fintype.ofFinite b.ι
  have e : Etched (H := Y b) (splice b.ξ b.t) := (etched_iff_etale _).mpr b.chart
  exact ⟨e.choose,e.choose_spec⟩

def star : Frame (H := H b) (ξ b) (t b) := by
  let := Fintype.ofFinite b.ι
  have e : Etched (H := H b) (splice (ξ b) (t b)) := by
    rw [etched_iff_etale]
    have eq : splice (ξ b) (t b) = AffineChart.algHom b.star.loc ∘ splice b.ξ b.t := by
      funext i;cases i <;> rfl
    rw [eq]
    exact b.chart.map (AffineChart.algHom b.star.loc) b.star.etale
  exact ⟨e.choose,e.choose_spec⟩

def along (a : ℂ → (H b).Mark) (z : ℂ) : b.Y.A →+* ℂ :=
  ((H b).eval (a z)).comp b.star.loc.ψ

abbrev Line (a : ℂ → (H b).Mark) := Vertical (ξ b) (t b) a

variable {b} {a : ℂ → (H b).Mark} {V : Coeff (H b) n}

lemma euler (v : Line b a) : Euler (n := n) (along b a) (base b).δ := by
  obtain ⟨p,hp⟩ := b.star.loc.exists_pass
  have eq (z : ℂ) : (Y b).eval (p.lift (a z)) = along b a z := by
    ext x
    rw [p.eval_lift]
    exact DFunLike.congr_fun (congrArg (H b |>.eval (a z) |>.comp)
      (congrArg Hom.ψ hp)) x
  have vv : Vertical (H := Y b) b.ξ b.t (p.lift ∘ a) := by
    filter_upwards [v] with z hz
    refine ⟨p.lift.continuous.continuousAt.comp hz.1,?_,fun i => ?_⟩
    · rw [Function.comp_apply,eq]
      exact hz.2.1
    filter_upwards [hz.2.2 i] with w hw
    rw [Function.comp_apply,Function.comp_apply,eq,eq]
    exact hw
  simpa only [Function.comp_apply,eq] using (base b).euler (n := n) vv

lemma clear (V : Coeff (H b) n) : ∃ k : ℕ, ∃ U : Matrix n n b.Y.A,
    U.map b.star.loc.ψ = (t b ^ k) • (star b).conn V := by
  let := b.star.loc.ψ.toAlgebra
  have := b.star.inlet.away
  obtain ⟨⟨_,k,rfl⟩,h⟩ := IsLocalization.exist_integer_multiples_of_finite
    (Submonoid.powers b.t) (fun i : n × n => (star b).conn V i.1 i.2)
  choose U hu using h
  refine ⟨k, Matrix.of (fun i j => U (i,j)), ?_⟩
  ext i j
  change b.star.loc.ψ (U (i,j)) = b.star.loc.ψ b.t ^ k * (star b).conn V i j
  rw [← map_pow]
  exact (hu (i,j)).trans (Algebra.smul_def _ _)

lemma equation (v : Line b a) (good : V.Good) {k : ℕ} {U : Matrix n n b.Y.A}
    (c : U.map b.star.loc.ψ = (t b ^ k) • (star b).conn V) :
    Equation (V.P ∘ a) (along b a) k U := by
  have hv : V.Sound := ⟨good.P_eq, good.pol, good.fits⟩
  filter_upwards [(star b).period hv v,v] with z h hz
  have eq : U.map (along b a z) = q z ^ k • ((star b).conn V).map ((H b).eval (a z)) := by
    change (U.map b.star.loc.ψ).map ((H b).eval (a z)) = _
    rw [c,mat_map_smul,map_pow]
    exact congrArg (fun x : ℂ => x ^ k • ((star b).conn V).map ((H b).eval (a z))) hz.2.1
  rw [eq,inv_smul_smul₀ (pow_ne_zero k (q_ne z))]
  exact h

lemma orbit (v : Line b a) (good : V.Good) (s : Simple a)
    {T : GL n ℂ} (m : Meridian V.toArithmeticSystem a T) (h : IsNilpotent (T.val - 1)) :
    ∃ G : ExponentialGauge n, G.d = 1 ∧ Orbit G (V.P ∘ a) := by
  obtain ⟨u,w⟩ := s.soft good.moderate m.cont
  have hv : V.Sound := ⟨good.P_eq, good.pol, good.fits⟩
  refine ⟨⟨T.val,1,one_pos,by rwa [pow_one]⟩,rfl,?_,?_,u,w⟩
  · exact ((star b).period hv v).mono fun _ h => h.differentiableAt
  filter_upwards [m.period] with z hz
  obtain ⟨e,eq⟩ := hz
  simp only [Function.comp_apply,good.P_eq _ _ e,eq,Units.val_mul]

end Chart
end JSP1045.Prym.Lattice
#print axioms JSP1045.Prym.Lattice.Chart.euler
#print axioms JSP1045.Prym.Lattice.Chart.clear
#print axioms JSP1045.Prym.Lattice.Chart.equation
#print axioms JSP1045.Prym.Lattice.Chart.orbit
