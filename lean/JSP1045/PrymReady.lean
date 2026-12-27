module
public import JSP1045.PrymPanel

noncomputable section
namespace JSP1045.Prym

open OAI.NumberTheory.Transcendence
open AlgebraicGeometry CategoryTheory Module Cell Geo Function Groups Matrix
open PeriodBounds.GeometricFamilies PeriodBounds.MarkedSystems MumfordTate
open IteratedPeriods
variable {H : Hall} {n : Type} [Fintype n] [DecidableEq n]
  {Y : Cell (SchFT H.A)}

public theorem prepared_family {ι : Type} {B : RationalPrincipalOpen ι} (X : CohomologyFamily B)
    (hi : X.d = 1) {d : B.R →+* H.A} {f : Along Y X.cell (Sp.map d)}
    (hc : IsBC d (f.pullN X.d)) (e : X.Frame n)
    (hy : Compatible Y) (pan : ∀ m : Marking H n Y 1,
      ∀ d : Basis n H.A (Y.HN 1), ∃ Q : Panel 2 H n,
        m.DefinesPeriodFrame d Q ∧ ((∃ ω, Q.Fits ω) → Q.Sound)) :
    PreparedFamily (H := H) X f e := by
  refine ⟨hy, fun m _ => ?_⟩
  have h : ∀ (i : ℤ), i = 1 → ∀ m : Marking H n Y i,
      ∀ d : Basis n H.A (Y.HN i), ∃ Q : Panel 2 H n,
        m.DefinesPeriodFrame d Q ∧ ((∃ ω, Q.Fits ω) → Q.Sound) := by
    rintro _ rfl
    exact pan
  obtain ⟨Q,hQ,a⟩ := h X.d hi m (hc.basis e)
  refine ⟨Q,hQ.toDefinesRail,fun s => ?_,a⟩
  have hE : ⇑(hc.basis e) = fun i => f.pullN X.d (e i) := funext (hc.basis_apply e)
  rw [← hE]
  intro T _
  exact hQ.period s

end JSP1045.Prym
#print axioms JSP1045.Prym.prepared_family
