import JSP1045.PrymDivTwinLin
import JSP1045.PrymDivTwinPull
/-! The discontinuities of the chosen frame are immaterial:
on the overlap the denominator is a unit, and its reciprocal
commutes with every base change. -/
noncomputable section
set_option maxHeartbeats 125000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Function TopologicalSpace
open OAI.NumberTheory.Transcendence LogSch LogFam
variable {S T : Scheme.{0}} {X : SFT S} {Y : SFT T}
    {L : X.X.Line} {U V : Opens X.X} {s f h : X.X.Raw}
    {φ : T ⟶ S} {q : Y.X ⟶ X.X}

lemma ratio_change {A B : Scheme.{0}} {s : A.Raw} (q : B ⟶ A) (h : A.Raw) (x : B)
    (u : IsUnit (s (q x))) :
    q.rawMap (ratio s h) x = ratio (q.rawMap s) (q.rawMap h) x := by
  have e : q.mapOs x (recip s (q x)) = recip (q.rawMap s) x := by
    apply (u.map (q.mapOs x)).mul_left_cancel
    rw [← map_mul,recip_eq u,map_one]
    exact (recip_eq (s := q.rawMap s) (x := x) (u.map (q.mapOs x))).symm
  change q.mapOs x (recip s (q x) ^ 2 * h (q x)) =
    recip (q.rawMap s) x ^ 2 * q.mapOs x (h (q x))
  rw [map_mul,map_pow,e]

def Twin.move (D : Twin X L U V s f (ratio s h)) (e : q ≫ X.π = Y.π ≫ φ)
    (unit : ∀ x ∈ (U ⊓ V : Opens X.X), IsUnit (s x)) :
    Twin Y (q.lineMap L) (q ⁻¹ᵁ U) (q ⁻¹ᵁ V)
      (q.rawMap s) (q.rawMap f) (ratio (q.rawMap s) (q.rawMap h)) :=
  (D.pull e).change (fun x hx => ratio_change q h x (unit _ hx))

def Twin.moveOne (D : Twin X L U V s f 1) (e : q ≫ X.π = Y.π ≫ φ) :
    Twin Y (q.lineMap L) (q ⁻¹ᵁ U) (q ⁻¹ᵁ V) (q.rawMap s) (q.rawMap f) 1 :=
  (D.pull e).change (fun x _ => congrFun (map_one q.rawMap) x)

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.Twin.move
#print axioms JSP1045.Prym.Graph.Twin.moveOne
