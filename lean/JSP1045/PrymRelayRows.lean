import JSP1045.PrymOpenAnchor
import JSP1045.PrymGraphOutput

/-! Use the observed relative coordinates of the actual lower
family throughout the arithmetic and rational comparisons. -/
noncomputable section
set_option maxHeartbeats 810000
namespace JSP1045.Prym.NodeOrbit
open AlgebraicGeometry CategoryTheory SFT Function Set Matrix
open OAI.NumberTheory.Transcendence Cell Betti PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection
open Central Near MarkedSmoothing
local notation "L₂" => ℚ_[2]
local notation "ρ" => algebraMap ℚ L₂

variable {K T V J : Hall} {I : Type} {X : SNC K.A}
    {z : I → (base (Sp K.A) ⟶ X.U)} {N : ℕ}
    {M : Moving X z N (Sp.pt K.a.toRingHom)} {F : Family (K := K) M}
    {M' : Moving (completed F.Z) (unmarked (completed F.Z)) N (Sp.pt F.a.J.a.toRingHom)}
    {G : Family (K := F.a.J) M'} {e : Pass V G.a.J} (A : Star G e) (he : e.Principal)
    (g : Pass T A.S) (u : Pass J F.a.J) (p : Pass T J)
    (dim : ∀ x, X.U.π.rdim x = 1)
    (pc : PathConnectedSpace (X.U.pt (K.seat (K.loc K.zero))))

namespace Star
variable [Current] [StiffGeometry]

variable {E : F.Split} {D : F.CompleteSplit}
    {P : WholeCover (A.smoothing he).W (A.smoothing he).u (A.smoothing he).C}
    {D' : (A.smoothing he).CompactSplit}
    {Y : P.Face (A.smoothing he).m.transverse.sr D' (A.narrow g).ψ}
    {j : Cart (Sp.map (u.comp p).ψ) Y.Z F.Z.bar}
    {o : Common j D F.m.transverse.sr Y.E ((A.smoothing he).m.transverse.sr.pull Y.b.hom)}
    (R : F.Landing D E (A.smoothing he) P (A.narrow g) (u.comp p) Y j o)
    (E₀ : (A.smoothing he).Split)
    (c : SFT.Cart (Sp.map A.C.star.loc.ψ) (A.smoothing he).cov.curve P.curve)
    (hc : c.Comm c (A.smoothing he).cov.flip P.flip)
    {m n l : Type} [Fintype m] [DecidableEq m] [Fintype l] [DecidableEq l]
    [Fintype n] [DecidableEq n] 
    {B : ArithmeticSystem 2 A.C.star.U.H m}
    (M₀ : AntiMarking (A.smoothing he).cov.curve (A.smoothing he).cov.flip B)
    (s : T.Mark)
    (Q₀ : G.Split)
    {W₀ : SNC V.A} {D₀ : SchFT V.A} {u₀ : D₀ ⟶ W₀.U}
    {r₀ : Cart (Sp.map e.ψ) W₀.U G.Z.U}
    {t₀ : Cart (Sp.map e.ψ) D₀ (nodes (X := G.Z.U) Q₀ G.regular)}
    (ht₀ : t₀.Comm r₀ u₀ (glue Q₀ G.regular))
    {P₀ : ArithmeticSystem 2 V n} {l₀ : Marking V n (Cell.pair u₀) 1}
    (fr₀ : l₀.DefinesArithmeticTransport P₀)

    {W : SNC J.A} {D₁ : SchFT J.A} {i : D₁ ⟶ W.U}
    {r : Cart (Sp.map u.ψ) W.U F.Z.U}
    {t : Cart (Sp.map u.ψ) D₁ (nodes (X := F.Z.U) E F.regular)}
    (ht : t.Comm r i (glue E F.regular))
    {Q : ArithmeticSystem 2 J l} {k : Marking J l (Cell.pair i) 1}
    (fr : k.DefinesArithmeticTransport Q)
    (sc₀ : Scalars L₂ (sailAction P₀ (A.p.lift A.s)))
    (sc : Scalars L₂ (sailAction Q (p.lift s)))
    (pu : u.Pointed) (hp : p.Principal)
    (inj : Injective (T.eval s)) (nt : Nontrivial (D₁.pt (J.seat J.a)))
    {U : Hall} (f : Pass U T) (v : A.sourceRay he g (f.lift U.zero))


def open_observation (s : T.Mark) (b : A.sourceRay he g s) :
    (m → L₂) → (l → L₂) → Prop :=
  R.face.observed c M₀ (openCoord u p E ht k s) E₀ (A.faceMap.comp g.pt) b

include dim pc hc ht₀ fr₀ ht fr sc₀ sc pu hp inj nt in
theorem anchors {U : Hall} :
    ∀ (f : Pass U T) v, A.returned he g p f Q B v
      (A.open_observation he g u p R E₀ c M₀ ht (k := k) _ v) :=
  fun f v => A.open_anchor he g u p dim pc R E₀ c hc M₀ s Q₀ ht₀ fr₀ ht fr sc₀ sc pu hp inj nt f v

include dim pc hc in
theorem open_columns {r' : Type} [Fintype r'] [DecidableEq r']
    (b : A.sourceRay he g s) (C : Matrix m r' ℚ) (bij : Function.Bijective C.mulVec)
    (L : Matrix r' r' ℚ) (hi : C.map ρ * (1 + L.map ρ) = (B.tr _ _ b.inertia).val * C.map ρ) :
    let H := fun x w => A.open_observation he g u p R E₀ c M₀ ht (k := k) s b (C.map ρ *ᵥ x) w
    L * L = 0 ∧ (∀ v w, H v w ↔ (v,w) ∈ spanGraph (overQ H)) ∧
    ∃ (d : ℕ) (i : Matrix r' (Fin d) ℚ) (j : Matrix l (Fin d) ℚ),
      Function.Injective i.mulVec ∧ Function.Surjective j.mulVec ∧ L.mulVecLin.ker ≤ i.mulVecLin.range ∧
      ∀ v w, overQ H v w ↔ ∃ x, i *ᵥ x = v ∧ j *ᵥ x = w :=
  OpenFace.quotient_columns (Z := A.smoothing he) (B := B) (x := T.loc s)
    (f₀ := A.faceMap.comp g.pt) c hc M₀ (openCoord u p E ht k s) C bij
    (face_dim (F := G) (compact_dim F.Z (face_dim (F := F) dim))) b
    (A.face_conn (F.completed_conn pc)) R.face E₀ (A.narrow_face he g) L hi

end Star
end JSP1045.Prym.NodeOrbit
#print axioms JSP1045.Prym.NodeOrbit.Star.open_columns
#print axioms JSP1045.Prym.NodeOrbit.Star.anchors
