import JSP1045.PrymNodeCompute

/-! Formula for the full pencil in a common local coordinate. In
particular all variation with the axis is through regular scalars. -/
noncomputable section
set_option maxHeartbeats 260000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Scheme
open OAI.NumberTheory.Transcendence LogFam LogSch

variable {K R : Type} [Field K] [CommRing R] {P : SNC K}
    {ι : Type} [Fintype ι] {X Y : SchFT R} {q : X.X ⟶ P.bar.X}
    {φ : Sp R ⟶ Sp K} (e : q ≫ P.bar.π = X.π ≫ φ)
    (t : R) (c : ι → R)

def scalarPencil (X : SchFT R) (q : X.X ⟶ P.bar.X)
    (a d : P.bar.X.Raw) (b : ι → P.bar.X.Raw) : X.X.Raw :=
  q.rawMap a - X.π.spCoord t * q.rawMap d -
    (X.π.spCoord t)^2 * (∑ i, X.π.spCoord (c i) * q.rawMap (b i))

theorem pencil_basis {v s a d : P.bar.X.Raw} {b : ι → P.bar.X.Raw}
    {A D : (omega P.bar).Raw} {B : ι → (omega P.bar).Raw}
    (p : Y ⟶ X) {y : Y.X.Raw} {m : (omega Y).Raw}
    (eq : y • m = (differential p).rawMap (pencilForm (P := P) (X := X) e t c A D B))
    (z : Y.X)
    (ha : InBasis P.bar v s A a (q (p.hom z)))
    (hd : InBasis P.bar v s D d (q (p.hom z)))
    (hb : ∀ i, InBasis P.bar v s (B i) (b i) (q (p.hom z))) :
    InBasis Y (p.hom.rawMap (q.rawMap v) * y) (p.hom.rawMap (q.rawMap s)) m
      (p.hom.rawMap (scalarPencil (P := P) t c X q a d b)) z := by
  apply InBasis.root p eq
  apply InBasis.sub
  · exact (ha.pull (Y := X) e).sub ((hd.pull (Y := X) e).scale _)
  exact (InBasis.sum (fun i => ((hb i).pull (Y := X) e).scale (X.π.spCoord (c i)))).scale _

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.pencil_basis
