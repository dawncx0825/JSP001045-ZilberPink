import JSP1045.PrymDivCart
import JSP1045.PrymInterior

/-! Scheme-theoretic base change from the full linear system to
the interior of the chosen smoothing, with its involution. -/
noncomputable section
set_option maxHeartbeats 320000
namespace JSP1045.Prym.InteriorCover
open AlgebraicGeometry CategoryTheory Scheme
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients

variable {K J : Hall} {X : SchFT K.A} {L : X.X.Line} {s h : X.X.Raw}
    {W : BranchSystem L s h X.π} {u : Pass J K} {C : FreeBase (hallChart J) W.ι}
    (P : InteriorCover W u C)

abbrev branch (_P : InteriorCover W u C) := C.star.loc.ψ ∘ C.branch (u.ψ ∘ W.c) (u.ψ ∘ W.a)
abbrev baseRing (_P : InteriorCover W u C) := (C.star.loc.ψ.comp C.x.ψ).comp u.ψ
abbrev proj := W.param P.baseRing P.branch

structure Comparison (D : W.system) where
  j : P.D.Y ⟶ D.Y
  pb : IsPullback j (P.D.p ≫ P.p) (D.p ≫ W.paramMap) P.proj
  base : j ≫ D.p ≫ W.forgetParam = P.D.p ≫ P.q
  value : j.rawMap D.y = P.D.y
  deck : P.D.universal.deck ≫ j = j ≫ D.universal.deck

lemma compare (D : W.system) : Nonempty (P.Comparison D) := by
  obtain ⟨j,pb,b,v,d⟩ := W.system_square D P.pb P.branch P.D
  exact ⟨⟨j,pb,b,v,d⟩⟩

lemma proj_pt (x : (Sp C.star.U.A).pt ℂ) :
    P.proj.pt x = AffineSpace.pt ((Sp.map P.baseRing).pt x) (x.toRingHom ∘ P.branch) :=
  W.param_pt _ _ x

end JSP1045.Prym.InteriorCover
#print axioms JSP1045.Prym.InteriorCover.compare
