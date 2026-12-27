import JSP1045.PrymOpenReady
import JSP1045.PrymNearStarNarrow

/-! The compact family supplies the graph columns for the smaller
one. The latter is still measured on its own marked curve. -/
noncomputable section
set_option maxHeartbeats 690000
namespace JSP1045.Prym.NodeOrbit
open AlgebraicGeometry CategoryTheory SFT Function Set Matrix
open OAI.NumberTheory.Transcendence Cell Betti PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open OAI.AlgebraicGeometry.ZilberPink Tangent
open Central Near MarkedSmoothing
local notation "L₂" => ℚ_[2]
local notation "ρ" => algebraMap ℚ L₂

variable {K T V : Hall} {I : Type} {X : SNC K.A}
    {z : I → (base (Sp K.A) ⟶ X.U)} {N : ℕ}
    {M : Moving X z N (Sp.pt K.a.toRingHom)} {F : Family (K := K) M}
    {M' : Moving (completed F.Z) (unmarked (completed F.Z)) N (Sp.pt F.a.J.a.toRingHom)}
    {G : Family (K := F.a.J) M'} {e : Pass V G.a.J} (A : Star G e) (he : e.Principal)
    (g : Pass T A.S) (q : Pass T F.a.J)
    (dim : ∀ x, X.U.π.rdim x = 1)
    (pc : PathConnectedSpace (X.U.pt (K.seat (K.loc K.zero))))

namespace Star
variable [Current] [StiffGeometry]

variable {E : F.Split} {D : F.CompleteSplit}
    {P : WholeCover (A.smoothing he).W (A.smoothing he).u (A.smoothing he).C}
    {D' : (A.smoothing he).CompactSplit}
    {Y : P.Face (A.smoothing he).m.transverse.sr D' (A.narrow g).ψ}
    {j : Cart (Sp.map q.ψ) Y.Z F.Z.bar}
    {o : Common j D F.m.transverse.sr Y.E ((A.smoothing he).m.transverse.sr.pull Y.b.hom)}
    (R : F.Landing D E (A.smoothing he) P (A.narrow g) q Y j o)
    (E₀ : (A.smoothing he).Split)
    (c : SFT.Cart (Sp.map A.C.star.loc.ψ) (A.smoothing he).cov.curve P.curve)
    (hc : c.Comm c (A.smoothing he).cov.flip P.flip)
    {m n l : Type} [Fintype m] [DecidableEq m] [Fintype l] [DecidableEq l]
    [Fintype n] [DecidableEq n] 
    {B : ArithmeticSystem 2 A.C.star.U.H m}
    (M₀ : AntiMarking (A.smoothing he).cov.curve (A.smoothing he).cov.flip B)
    (s : T.Mark)
    (θ : (l → ℚ) ≃ₗ[ℚ] (Cell.pair (glue (X := F.Z.U) E F.regular)).HB (F.targetMap q (T.loc s)) ℚ 1)
    (Q₀ : G.Split)
    {W₀ : SNC V.A} {D₀ : SchFT V.A} {u₀ : D₀ ⟶ W₀.U}
    {r₀ : Cart (Sp.map e.ψ) W₀.U G.Z.U}
    {t₀ : Cart (Sp.map e.ψ) D₀ (nodes (X := G.Z.U) Q₀ G.regular)}
    (ht₀ : t₀.Comm r₀ u₀ (glue Q₀ G.regular))
    {P₀ : ArithmeticSystem 2 V n} {l₀ : Marking V n (Cell.pair u₀) 1}
    (fr₀ : l₀.DefinesArithmeticTransport P₀)

include dim pc hc ht₀ fr₀ in
theorem small_data
    (nt : Nontrivial ((nodes (X := F.Z.U) E F.regular).pt (F.targetMap q (T.loc s)))) :
    ∃ (a : A.atMark A.s) (i : Matrix m n ℚ) (R₀ : Matrix m m ℚ)
      (d : ℕ) (γ : Matrix n (Fin d) ℚ) (b : A.sourceRay he g s), ∃ D₁ β,
      Ray.Test B (P₀.pull A.p) A.s a i R₀ ∧ GraphColumns l₀ (A.p.lift A.s) γ ∧
      OpenData (R.face.observed c M₀ θ E₀ (A.faceMap.comp g.pt) b)
        (A.residue B (A.pushRay he g b))
        ((Ray.move B A.s (g.lift s) a (A.pushRay he g b) (Ray.track A.s (g.lift s))).val *
          i.map ρ * γ.map ρ)
        (fun w => forgetB _ ℚ 1 (glue E F.regular) (θ w) = 0) D₁ β := by
  obtain ⟨a,i,L,η,h,read,forg⟩ := A.narrow_test he Q₀ E₀ ht₀ fr₀ M₀ c hc g
    (compact_dim F.Z (face_dim (F := F) dim)) (F.completed_conn pc)
  obtain ⟨d,γ,graph,col⟩ := full_columns l₀ (A.p.lift A.s)
  let J (b : A.sourceRay he g s) :=
    (Ray.move B A.s (g.lift s) a (A.pushRay he g b) (Ray.track A.s (g.lift s))).val * i.map ρ
  have t := A.at_small he g q dim pc R (E₀ := E₀) c hc M₀ s θ (η s) γ
    (fun w => (col w).trans (forg s w).symm) nt J (read s)
  obtain ⟨b,D₁,β,hb⟩ := t
  exact ⟨a,i,L,d,γ,b,D₁,β,h,graph,hb⟩

end Star
end JSP1045.Prym.NodeOrbit
#print axioms JSP1045.Prym.NodeOrbit.Star.small_data
