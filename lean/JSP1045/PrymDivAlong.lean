import JSP1045.PrymDivTable
import JSP1045.PrymDivReadOpen
import JSP1045.PrymFilAxisTests
set_option linter.unusedSectionVars false
/-! Realization of a single chosen vector by the same cochain in
all lifted loops. The antisymmetrization is done on the cochain
pair, so no division by two enters the node comparison. -/
noncomputable section
set_option maxHeartbeats 110000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Matrix Function Module SFT Filter _root_.Topology
open OAI.NumberTheory.Transcendence Betti Cell PeriodBounds GeometricFamilies MarkedSystems Geo
open OAI.AlgebraicGeometry.ZilberPink Coefficients
open Near.Vary

local notation "𝓕" => 𝓝[>] (0:ℝ)

variable {J : Hall} {k : ℕ}
    {Y : SchFT J.A} {l : Y ⟶ Y} {V : Coeff J (Fin k)}
    {A : Type} [CommRing A] {σ : J.A →+* A} {W : SchFT A}
    (b : Cart (Sp.map σ) W Y) {N : AntiMarking Y l V.toArithmeticSystem}
    (z : (single W).HN 1) (v : Fin k → A)

variable {b z v}

variable {S : Scheme.{0}} {D : SFT S} {e : Sp J.A ⟶ S} {c : Cart e Y D}
    {p : C(D.X.pt ℂ,ℂ)} {q : ℂ × unitInterval → S.pt ℂ}
    {L : Loop p D.π.pt q} {a : ℝ → J.Mark}
    {d : C(D.X.pt ℂ,D.X.pt ℂ)}
    (hd : ∀ x, p (d x) = p x) (hb : ∀ x, D.π.pt (d x) = D.π.pt x)
    {t : ℝ → A →+* ℂ} {f : ℝ → ℂ}

theorem Measured.along (m : Measured b z v N)
    (along : ∀ᶠ ε in 𝓕, (t ε).comp σ = J.eval (a ε))
    (deck : ∀ x : Y.X.pt ℂ, c.hom.pt (l.hom.pt x) = d (c.hom.pt x))
    (h : N.AlongLoop c L a (fun ε => (V.P (a ε)).val *ᵥ (t ε ∘ v)) f) :
    AntiReading (Z := fun ε => W.pt (Sp.pt (t ε)))
      (fun _ x => c.hom.pt (b.hom.pt x.val)) (fun ε => rawN W (t ε) 1 z)
        L d hd hb f := by
  let δ := b.liftMap b l
  have comm : b.Comm b δ l := b.comm_liftMap b l
  have ds (x : W.X.pt ℂ) :
      c.hom.pt (b.hom.pt (δ.hom.pt x)) = d (c.hom.pt (b.hom.pt x)) := by
    rw [← Scheme.pt.pt_comp δ.hom,comm.eq,Scheme.pt.pt_comp,deck]
  exact AntiMarking.Follows.anti b d hd hb δ t z h along ds
    (Eventually.of_forall fun ε ht => m _ _ ht δ comm)

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.Measured.along
end



