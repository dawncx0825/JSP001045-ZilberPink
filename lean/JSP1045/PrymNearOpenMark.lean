import JSP1045.PrymNearNodes
import JSP1045.PrymNearPaths
import JSP1045.PrymOpenRay
import JSP1045.PrymNearStarNarrow

/-! The old marked pair, in the coordinates of the open face of the
enlarged smoothing. Its relation follows the original marking along
all geometric loops and all changes of marking. -/
noncomputable section
set_option maxHeartbeats 235000
namespace JSP1045.Prym.NodeOrbit.Star
open AlgebraicGeometry CategoryTheory SFT Matrix
open OAI.NumberTheory.Transcendence Cell Betti PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open OAI.AlgebraicGeometry.ZilberPink Jacobi Tangent
open MarkedSmoothing Central Near

variable {K T V J : Hall} {I : Type} {X : SNC K.A}
    {z : I → (base (Sp K.A) ⟶ X.U)} {N : ℕ}
    {M : Moving X z N (Sp.pt K.a.toRingHom)} {F : Family (K := K) M}
    {M' : Moving (completed F.Z) (unmarked (completed F.Z)) N (Sp.pt F.a.J.a.toRingHom)}
    {G : Family (K := F.a.J) M'} {e : Pass V G.a.J} (A : Star G e) (he : e.Principal)
    (g : Pass T A.S) (u : Pass J F.a.J) (p : Pass T J)
    (E : F.Split) (E₀ : (A.smoothing he).Split)
    {Y : SNC J.A} {D : SchFT J.A} {i : D ⟶ Y.U}
    {r : Cart (Sp.map u.ψ) Y.U F.Z.U}
    {t : Cart (Sp.map u.ψ) D (nodes (X := F.Z.U) E F.regular)}
    (ht : t.Comm r i (glue E F.regular))
    {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {Q : ArithmeticSystem 2 J n} {l : Marking J n (Cell.pair i) 1}
    (fr : l.DefinesArithmeticTransport Q) [StiffGeometry] [Current]
    {B : ArithmeticSystem 2 A.C.star.U.H m}
    (M₀ : AntiMarking (A.smoothing he).cov.curve (A.smoothing he).cov.flip B)
    {R : WholeCover (A.smoothing he).W (A.smoothing he).u (A.smoothing he).C}
    (c : Cart (Sp.map A.C.star.loc.ψ) (A.smoothing he).cov.curve R.curve)
    (H : (A.smoothing he).OpenFace R (A.narrow g) (Y := F.Z.U) E F.regular (F.targetMap (u.comp p)))

omit [StiffGeometry] [Current] in
lemma seat_comp (x) : (Sp.map u.ψ).pt (J.seat (p.pt x)) =
    F.targetMap (u.comp p) x := u.toHom.seat (p.pt x)

def openCoord (l : Marking J n (Cell.pair i) 1) (s : T.Mark) :
    (n → ℚ) ≃ₗ[ℚ] (Cell.pair (glue (X := F.Z.U) E F.regular)).HB
      (F.targetMap (u.comp p) (T.loc s)) ℚ 1 :=
  FaceFrame.reverseCoord p _ (Cell.Along.isCart_pairCart ht) (seat_comp u p) l s

omit [StiffGeometry] [Current] in
theorem open_forget (s : T.Mark) (v : n → ℚ) :
    forgetB (F.targetMap (u.comp p) (T.loc s)) ℚ 1 (glue E F.regular)
      (openCoord u p E ht l s v) = 0 ↔
    forgetB (J.seat (J.loc (p.lift s))) ℚ 1 i ((l.b (p.lift s)).equivFun.symm v) = 0 :=
  FaceFrame.reverseForget p (seat_comp u p) ht l s v

omit [Current] [StiffGeometry] in
include fr in
theorem open_flat {a b : T.Mark} (q : Path.Homotopic.Quotient (T.loc a) (T.loc b)) (v : n → ℚ)
    (dim : ∀ x, X.U.π.rdim x = 1) :
    H.stable.rel.tr ℚ 1 q (openCoord u p E ht l a v) =
      openCoord u p E ht l b (((Q.pull p).betti a b q).val *ᵥ v) := by
  obtain ⟨et,pr,_,_⟩ := F.pull_geometry dim E u r i t ht
  obtain ⟨st,_⟩ := stiff_node J Y i
  exact FaceFrame.reverseFlat (s := a) (t := b) p _ (Cell.Along.isCart_pairCart ht)
    (seat_comp u p) l H.stable.rel st fr q v

omit [StiffGeometry] [Current] in
lemma narrow_face (x : T.Pt) :
    (A.smoothing he).pointBase ((A.smoothing he).C.Y.H.seat ((A.narrow g).pt x)) =
      (A.faceMap.comp g.pt) x := A.faceMap_apply he (g.pt x)

include fr in
theorem open_mark_eq (dim : ∀ x, X.U.π.rdim x = 1) :
    let η := openCoord u p E ht l;
      (∀ (s : T.Mark) (b : A.sourceRay he g s) (q : Path.Homotopic.Quotient (T.loc s) (T.loc s)) v w,
        H.observed c M₀ (η s) E₀ (A.faceMap.comp g.pt) b v w →
        H.observed c M₀ (η s) E₀ (A.faceMap.comp g.pt) b
          ((Ray.action B g s (A.pushRay he g b) (T.sail q)).val *ᵥ v)
          (((Q.pull p).tr s s (T.sail q)).val *ᵥ w)) ∧
      (∀ (s t : T.Mark) (a : A.sourceRay he g s) (b : A.sourceRay he g t) v w,
        H.observed c M₀ (η t) E₀ (A.faceMap.comp g.pt) b ((Ray.along B g (s := s) (t := t)
          (A.pushRay he g a) (A.pushRay he g b) (Ray.track s t)).val *ᵥ v) w ↔
        H.observed c M₀ (η s) E₀ (A.faceMap.comp g.pt) a v w) :=
  H.explicit_paths (o₀ := A.o) (f₀ := A.faceMap.comp g.pt) E₀ c M₀ g rfl A.zero
    (face_dim (F := G) (compact_dim F.Z (face_dim (F := F) dim)))
    (A.narrow_face he g) (openCoord u p E ht l) (A.narrow_zero he g) (Q.pull p)
    (fun {a b} q v => A.open_flat he g u p E ht fr H (a := a) (b := b) q v dim)

end JSP1045.Prym.NodeOrbit.Star
#print axioms JSP1045.Prym.NodeOrbit.Star.open_mark_eq
