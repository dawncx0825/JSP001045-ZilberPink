import JSP1045.PrymDivTwin

/-! Arbitrary coefficient change of the three terms of the pencil. -/
noncomputable section
set_option maxHeartbeats 185000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Function TopologicalSpace
open OAI.NumberTheory.Transcendence LogSch LogFam
variable {S T : Scheme.{0}} {X : SFT S} {Y : SFT T}
    {L : X.X.Line} {U V : Opens X.X} {s f a : X.X.Raw}
    {φ : T ⟶ S} {q : Y.X ⟶ X.X}

def ordinaryMap (e : q ≫ X.π = Y.π ≫ φ) :
    ((LogFam.ofSFT T).obj Y).Map ((LogFam.ofSFT S).obj X) (unitsMap φ) where
  hom := unitsMap q
  w := toUnits_ext e

def du (e : q ≫ X.π = Y.π ≫ φ) : ModSh.Map q.map𝒪 (omega X) (omega Y) :=
  (LogFam.Map.allows (ordinaryMap e)).omegaMap

lemma pull_overlap {A B : Type} [CommRing A] [CommRing B] {P : Prelog A}
    {Q : Prelog B} {D : Diff P} {E : Diff Q} {ρ : A →+* B} {ψ : P.Hom Q ρ}
    (e : D.Allows E ψ) (s f a : A) (l r : D.Omega)
    (h : l - r = s • correction D f a) :
    e.omegaMap l - e.omegaMap r = ρ s • correction E (ρ f) (ρ a) := by
  rw [← map_sub,h,map_smulₛₗ,correction_pull]

def Twin.pull (D : Twin X L U V s f a) (e : q ≫ X.π = Y.π ≫ φ) :
    Twin Y (q.lineMap L) (q ⁻¹ᵁ U) (q ⁻¹ᵁ V)
      (q.rawMap s) (q.rawMap f) (q.rawMap a) where
  l := (du e).rawMap D.l
  r := (du e).rawMap D.r
  left := fun {x} h => ((du e).twist L).regAt (x := x) (D.left h)
  right := fun {x} h => ((du e).twist L).regAt (x := x) (D.right h)
  sub x hx := pull_overlap (LogFam.Map.allows (ordinaryMap e) x)
    (s (q x)) (f (q x)) (a (q x)) (D.l (q x)) (D.r (q x)) (D.sub _ hx)

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.Twin.pull
