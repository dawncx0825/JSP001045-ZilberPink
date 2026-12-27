import JSP1045.PrymDivRepair
import JSP1045.PrymDivTwinPencil
import JSP1045.PrymDivTwinRatio
import JSP1045.PrymDivTwinLift
import JSP1045.PrymDivHN

/-! One algebraic de Rham column over the whole smooth parameter
scheme. Its two local forms and its transition function are prescribed
in terms of data chosen on the original curve. -/
noncomputable section
set_option maxHeartbeats 260000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Function TopologicalSpace
open OAI.NumberTheory.Transcendence LogSch LogFam Geo
variable {K R : Type} [Field K] [CommRing R] {P : SNC K}
    {L : P.bar.X.Line} {U V : Opens P.bar.X}
    {s h : P.bar.X.Raw} {ι : Type} [Fintype ι] {v : ι → P.bar.X.Raw}
    {w : CechPair P U V} {X Y : SchFT R} {q : X.X ⟶ P.bar.X}
    {φ : Sp R ⟶ Sp K} (e : q ≫ P.bar.π = X.π ≫ φ)
    (t : R) (c : ι → R)

def pencilForm (d a : (omega P.bar).Raw) (b : ι → (omega P.bar).Raw) :
    (omega X).Raw :=
  (du e).rawMap d - X.π.spCoord t • (du e).rawMap a -
    (X.π.spCoord t)^2 • (∑ i, X.π.spCoord (c i) • (du e).rawMap (b i))

variable [IsLocallyNoetherian X.X] [Smooth X.π] [Smooth Y.π] (p : Y ⟶ X) {y : Y.X.Raw}

def movingDisc (q : X.X ⟶ P.bar.X) (s h : P.bar.X.Raw) (v : ι → P.bar.X.Raw) : X.X.Raw :=
  Node.disc (q.rawMap s) (q.rawMap h) (X.π.spCoord t)
    (∑ i, X.π.spCoord (c i) * q.rawMap (v i))

theorem Repaired.family (E : Repaired w L s h v)
    (r : RootUniversal (q.lineMap L) (movingDisc (X := X) (P := P) t c q s h v) p.hom y)
    (rd : ((q.lineMap L)^2).Reg (movingDisc (X := X) (P := P) t c q s h v))
    (two : ∀ x, IsUnit (2 : X.X.Os x)) (dx : ∀ x, X.π.rdim x = 1)
    (dy : ∀ z, Y.π.rdim z = 1) (rs : (q.lineMap L).Reg (q.rawMap s))
    (cover : U ⊔ V = ⊤) (unit : ∀ x ∈ (U ⊓ V : Opens P.bar.X), IsUnit (s x)) :
    ∃ (m n : (omega Y).Raw),
      y • m = (differential p).rawMap (pencilForm e t c E.d.l E.a.l (fun i => (E.b i).l)) ∧
      y • n = (differential p).rawMap (pencilForm e t c E.d.r E.a.r (fun i => (E.b i).r)) ∧
      Nonempty (Patched (od Y) (p.hom ⁻¹ᵁ (q ⁻¹ᵁ U)) (p.hom ⁻¹ᵁ (q ⁻¹ᵁ V)) m n
        (overlap p (q.rawMap s) y (q.rawMap w.f))) := by
  obtain ⟨D,hl,hr⟩ := Twin.pencil (w := fun i => q.rawMap (v i)) t c (E.d.moveOne e)
    (E.a.move e unit) (fun i => (E.b i).move e unit)
  have hc : (q ⁻¹ᵁ U) ⊔ (q ⁻¹ᵁ V) = ⊤ := by
    change q ⁻¹ᵁ (U ⊔ V) = ⊤
    rw [cover]
    rfl
  obtain ⟨m,n,hm,hn,a⟩ := D.patch p r rd two dx dy rs hc
    (fun {x} hx => q.map𝒪.regAt (x := x) (w.reg hx))
    (fun x hx => (unit _ hx).map (q.mapOs x)) (fun _ _ => rfl)
  rw [hl] at hm
  rw [hr] at hn
  exact ⟨m,n,hm,hn,a⟩

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.Repaired.family
