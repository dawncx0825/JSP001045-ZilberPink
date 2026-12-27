import JSP1045.PrymDivChartAxis

/-! A logarithmic lattice of the given de Rham coefficient in all fixed
slices of an étale chart, determined from a single generic slice. -/
noncomputable section
set_option maxHeartbeats 145000
namespace JSP1045.Prym.Lattice.Chart
open Matrix Filter Topology
open OAI.NumberTheory.Transcendence OAI.AlgebraicGeometry.ZilberPink
open PeriodBounds MarkedSystems Coefficients FlagGeneration.LogLattice Jacobi
open scoped Matrix.Norms.Operator

variable {S : Hall} {n : Type} [DecidableEq n] [Fintype n]
    {b : CurveInduction S} {σ : b.Y.A →+* ℂ} {p : ℂ → b.Y.Pt}
    {a : ℂ → (H b).Mark} {V : Coeff (H b) n}

def Unipotent (V : Coeff (H b) n) (p : ℂ → b.Y.Pt) :=
  ∀ a T, Rides b p a → Meridian V.toArithmeticSystem a T → IsNilpotent (T.val - 1)

structure Model (b : CurveInduction S) (V : Coeff (H b) n) where
  σ : b.Y.A →+* ℂ
  zero : σ b.t = 0
  kernel : ∀ x, σ x = 0 → b.t ∣ x
  k : ℕ
  U : Matrix n n b.Y.A
  clear : U.map b.star.loc.ψ = (t b ^ k) • (star b).conn V
  L : Logarithmic b.t σ V.grade (base b).δ k U

theorem Probe.model (d : Probe b σ p) (ht : ∀ x, σ x = 0 → b.t ∣ x)
    (good : V.Good) (uni : Unipotent (b := b) V p) : Nonempty (Model b V) := by
  obtain ⟨a,T,r,m⟩ := d.meridian V
  have v := d.line r m.cont
  obtain ⟨G,hg,o⟩ := orbit v good (d.simple_star r) m (uni a T r m)
  obtain ⟨k,U,c⟩ := clear V
  obtain ⟨L⟩ := logarithmic (d.along_axis r) ht V.grade hg o
    (euler v) (equation v good c)
  exact ⟨⟨σ,d.axis.zero,ht,k,U,c,L⟩⟩

namespace Model
variable (D : Model b V)

def period (x : (H b).Mark) :=
  let φ := ((H b).eval x).comp b.star.loc.ψ
  (φ b.t ^ D.L.m)⁻¹ • ((V.P x).val * D.L.D.map φ)

def residue (p : b.Y.Pt) := (p D.L.a)⁻¹ • D.L.C.map p.toRingHom

lemma nil (y : b.Y.Pt) (z : y b.t = 0) : IsNilpotent (D.residue y) :=
  (nilpotent_all D.kernel D.L.nil y.toRingHom z).smul _

lemma vertical (good : V.Good) (v : Line b a) (nz : ∀ᶠ z in high, along b a z D.L.a ≠ 0) :
    ∀ᶠ z in high, HasDerivAt (fun w => D.period (a w))
      (D.period (a z) * (tau • D.residue (b.star.loc.pt ((H b).loc (a z))))) z := by
  have u : ∀ᶠ z in high, along b a z b.t = q z := v.mono fun _ h => h.2.1
  have eq : (fun w => D.period (a w)) =ᶠ[high]
      change (along b a) D.L.D D.L.m (fun w => (V.P (a w)).val) := by
    filter_upwards [u] with z hz
    rw [change,← hz]
    rfl
  filter_upwards [high_nhds eq,
    D.L.specialize u nz (euler v) (equation v good D.clear)] with z he h
  rw [show D.period (a z) = _ from he.self_of_nhds]
  exact h.congr_of_eventuallyEq he

end Model
end JSP1045.Prym.Lattice.Chart
#print axioms JSP1045.Prym.Lattice.Chart.Probe.model
#print axioms JSP1045.Prym.Lattice.Chart.Model.vertical
