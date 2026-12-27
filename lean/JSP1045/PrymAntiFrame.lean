import JSP1045.PrymAntiSystem
import JSP1045.PrymDivRealize

/-! The arithmetic marking cut out by a given de Rham frame and the
rational matrix of the injection of its anti-invariant panel. -/
noncomputable section
set_option maxHeartbeats 205000
namespace JSP1045.Prym
open AlgebraicGeometry CategoryTheory Matrix Function Module SFT
open OAI.NumberTheory.Transcendence Cell PeriodBounds GeometricFamilies MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Coefficients

variable {H : Hall} {X : SchFT H.A} {j : X ⟶ X}
    {n k : ℕ} {R : Panel 2 H (Fin n)} {Q : Panel 2 H (Fin k)}
    (m : Marking H (Fin n) (single X) 1) {d : Basis (Fin n) H.A ((single X).HN 1)}
    (τ : R.Map R) (a : Q.Map R)

def AntiMarking.fromFrame (lat : m.Lattice) (fr : m.DefinesPeriodFrame d R)
    (t : ∀ s, Expresses τ.β (pullB (H.seat (H.loc s)) ℚ 1 (singleMap j) ∘ m.b s) (m.b s))
    (i : a.Mono) (h : (Matrix.toLin' a.β).range = (Matrix.toLin' (τ.β + 1)).ker) :
    AntiMarking X j Q.toArithmeticSystem :=
  ⟨n,R.toArithmeticSystem,m,lat,fr.toDefinesRail.toDefinesArithmeticTransport,τ.β,t,
    a.β,i,h,a.ar⟩

theorem Displayed.anti (h : Displayed H X j Q) :
    Nonempty (AntiMarking X j Q.toArithmeticSystem) := by
  obtain ⟨l,m,b,R,τ,a,lat,fr,_,_,_,_,_,_,t,i,e,_⟩ := h
  exact ⟨AntiMarking.fromFrame m τ a lat fr t i e⟩

end JSP1045.Prym
#print axioms JSP1045.Prym.Displayed.anti
