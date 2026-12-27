import JSP1045.PrymStarCompact
import JSP1045.PrymMarkedView

/-! A compact comparison using the marking and arithmetic system from
Mobile and the anti-invariant marking on the actual star. -/
noncomputable section
set_option maxHeartbeats 670000
namespace JSP1045.Prym.NodeOrbit.Star
open AlgebraicGeometry CategoryTheory Function SFT Matrix
open OAI.NumberTheory.Transcendence Cell Betti PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open OAI.AlgebraicGeometry.ZilberPink Jacobi Tangent
open MarkedSmoothing Central
local notation "L₂" => ℚ_[2]
local notation "ρ" => algebraMap ℚ L₂

variable {K V : Hall} {I : Type} {X : SNC K.A}
    {z : I → (base (Sp K.A) ⟶ X.U)} {N : ℕ}
    {M : Moving X z N (Sp.pt K.a.toRingHom)} {F : Family (K := K) M}
    {e : Pass V F.a.J} (A : Star F e) (he : e.Principal)
    (Q : F.Split) (E : (A.smoothing he).Split)
    {Y : SNC V.A} {D : SchFT V.A} {u : D ⟶ Y.U}
    {r : Cart (Sp.map e.ψ) Y.U F.Z.U}
    {t : Cart (Sp.map e.ψ) D (nodes (X := F.Z.U) Q F.regular)}
    (ht : t.Comm r u (glue Q F.regular))
    {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {P : ArithmeticSystem 2 V n} {l : Marking V n (Cell.pair u) 1}
    (fr : l.DefinesArithmeticTransport P) [StiffGeometry] [Current]
    {B : ArithmeticSystem 2 A.C.star.U.H m}
    (M₀ : AntiMarking (A.smoothing he).cov.curve (A.smoothing he).cov.flip B)
    {R : WholeCover (A.smoothing he).W (A.smoothing he).u (A.smoothing he).C}
    (c : Cart (Sp.map A.C.star.loc.ψ) (A.smoothing he).cov.curve R.curve)
    (hc : c.Comm c (A.smoothing he).cov.flip R.flip)

include hc ht fr in
theorem compact_test (dim : ∀ x, X.U.π.rdim x = 1)
    (pc : PathConnectedSpace (X.U.pt (K.seat (K.loc K.zero))))
    (all : Set.range X.j.hom = Set.univ) :
    ∃ (a : A.atMark A.s) (j : Matrix m n ℚ) (T : Matrix m m ℚ)
      (η : ∀ s : A.S.Mark, (n → ℚ) ≃ₗ[ℚ] (A.smoothing he).relAt E (A.faceMap (A.S.loc s))),
      Ray.Test B (P.pull A.p) A.s a j T ∧
      (∀ (s : A.S.Mark) (b : A.atMark s) v w,
        observed c M₀ (η s) b v w ↔
          ((Ray.move B A.s s a b (Ray.track A.s s)).val * j.map ρ) *ᵥ w = v) ∧
      (∀ s v, forgetB _ ℚ 1 (glue E (A.smoothing he).reg) (η s v) = 0 ↔
        forgetB _ ℚ 1 u ((l.b (A.p.lift s)).equivFun.symm v) = 0) := by
  obtain ⟨et,pr,_,_⟩ := F.pull_geometry dim Q e r u t ht
  obtain ⟨st,_⟩ := stiff_node V Y u
  obtain ⟨i,k,h⟩ := A.pair_view he Q E ht
  let Z := A.smoothing he
  let η := FaceFrame.coord A.p _ (Cell.Along.isCart_pairCart h) (A.faceMap_eq) l
  have full := face_all (F := F) all
  have d := face_dim (F := F) dim
  obtain ⟨a,j,T,hj,read⟩ := compact_everywhere (Z := Z) (E := E) (o := A.o) (f := A.faceMap)
    A.s c hc M₀ η (P.pull A.p) d (A.face_conn pc) full A.zero (A.faceMap_apply he)
      (fun {s t} p w => FaceFrame.flat (s := s) (t := t) A.p _
        (Cell.Along.isCart_pairCart h) A.faceMap_eq l (Z.split_stable E d A.faceMap).rel st fr p w)
  exact ⟨a,j,T,η,hj,read,fun s v => FaceFrame.forget_iff A.p A.faceMap_eq h l s v⟩

end JSP1045.Prym.NodeOrbit.Star
#print axioms JSP1045.Prym.NodeOrbit.Star.compact_test
