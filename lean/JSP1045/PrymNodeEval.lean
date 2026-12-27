import JSP1045.PrymDivAntiOmega
import OAI.NumberTheory.Transcendence.Geo.An.TangentComparison

/-! Evaluate a regular differential in a relative analytic tangent
direction using the ordinary algebraic stalk of its fibre. -/
noncomputable section
set_option maxHeartbeats 300000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Scheme
open OAI.NumberTheory.Transcendence LogFam LogSch Analytic

private theorem realize {A B : Type} [CommRing A] [CommRing B] {P : Prelog A} {Q : Prelog B}
    {f : A →+* B} {φ : P.Hom Q f} (s : φ.IsStrict)
    {x : B →+* ℂ} (v : f.Tangent x) :
    ∃ l : (Diff.rel φ).Omega →ₛₗ[x] ℂ, ∀ a, l ((Diff.rel φ).dx a) = v a := by
  have h : (Diff.rel φ).IsOrd x v := by
    refine ⟨fun a b => map_add v a b,fun a b => v.leibniz a b,?_,?_⟩
    · rintro _ ⟨r,rfl⟩
      exact v.base _
    · exact fun h => False.elim h
  obtain ⟨t,h⟩ := h.rel_lift s
  exact ⟨h.lift,h.lift_dx⟩

variable {S : Scheme.{0}} {X : SFT S} {z : X.X.pt ℂ}

def applyForm (v : X.π.Tangent z) : omega X z.support →ₛₗ[z.evalOs] ℂ :=
  (realize (unitsMap_strict X.π z.support) v).choose

lemma applyForm_dx (v : X.π.Tangent z) (a : X.X.Os z.support) :
    applyForm (X := X) v (((od X).stalk z.support).dx a) = v a :=
  (realize (unitsMap_strict X.π z.support) v).choose_spec a

variable {s : S.pt ℂ} {w : X.π.An s}

def analyticValue (v : Tg w) (m : (omega X).Raw) : ℂ :=
  applyForm (X := X) (X.π.tgToTangent w v) (m w.val.support)

lemma analyticValue_exact (v : Tg w) (a : X.X.Raw) (ha : X.X.RegAt w.val.support a)
    (m : (omega X).Raw)
    (hm : m w.val.support = ((od X).stalk w.val.support).dx (a w.val.support)) :
    analyticValue (X := X) v m = v.eval (fun x => x.val.eval a) := by
  rw [analyticValue,hm,applyForm_dx]
  exact X.π.tgToTangent_raw v ha

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.analyticValue_exact
