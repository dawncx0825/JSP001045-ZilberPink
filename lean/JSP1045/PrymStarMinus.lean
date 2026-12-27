import JSP1045.PrymNearStar
import JSP1045.PrymDivDiskDeck
import JSP1045.PrymAntiSystem
import JSP1045.PrymNearbyMinus

/-! Smooth-fiber coordinates for the specialization graph and its
actual monodromy endomorphism. -/
noncomputable section
set_option maxHeartbeats 860000
namespace JSP1045.Prym.WholeCover
open AlgebraicGeometry CategoryTheory Scheme SFT Function Matrix
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi
open Betti MumfordTate.M Milnor Near Near.Corners.Comparison Central
open scoped unitInterval

variable {K J : Hall} {X : SchFT K.A} {L : X.X.Line} {s h : X.X.Raw}
    {W : BranchSystem L s h X.π} {u : Pass J K}
    {C : FreeBase (hallChart J) W.ι}
    {b : (Sp (MvPolynomial C.ι J.E)).pt ℂ} {y : C.forget.An b}
    (F : WholeCover W u C) (a : SectionAt (W := W) y)
    {P : InteriorCover W u C} (A : Cart (Sp.map C.star.loc.ψ) P.curve F.curve)
    {x : C.star.U.Pt} {ε : ℝ}
    (hx : (Sp.map C.star.loc.ψ).pt (C.star.U.H.seat x) = (a.j ε).val)

lemma disk_read (v : P.betti x) :
    F.diskBetti a A hx (F.readStar A a hx v) = v := by
  let m := Cell.singleB (C.star.U.H.seat x) ℚ 1 P.curve
  let k := F.starView (P := P) A a hx
  let j : C(P.curve.pt (C.star.U.H.seat x), fiber (F.proj a) ε) := ⟨k,k.continuous⟩
  have id : (fromView k).comp j = ContinuousMap.id _ :=
    ContinuousMap.ext fun z => k.symm_apply_apply z
  change m.symm (pullH ℚ j 1 (pullH ℚ (fromView k) 1 (m v))) = v
  rw [← pullH_comp_apply,id,pullH_id,LinearMap.id_apply,LinearEquiv.symm_apply_apply]

variable (ha : A.Comm A P.flip F.flip)

def readMinus (ha : A.Comm A P.flip F.flip) :
    P.anti x ≃ₗ[ℚ] minusSpace (F.exchange a) (F.exchange_proj a) ε where
  toFun z := ⟨F.readStar A a hx z.val,by
    rw [in_minus,← F.disk_anti a A hx ha,F.disk_read]
    exact z.prop⟩
  invFun z := ⟨F.diskBetti a A hx z.val,
    (F.disk_anti a A hx ha _).mpr ((in_minus _ _).mp z.prop)⟩
  left_inv z := Subtype.ext (F.disk_read a A hx z.val)
  right_inv z := Subtype.ext ((F.diskBetti a A hx).injective (F.disk_read a A hx _))
  map_add' _ _ := Subtype.ext (map_add (F.readStar A a hx) _ _)
  map_smul' _ _ := Subtype.ext (map_smul (F.readStar A a hx) _ _)

variable {m : Type} [Fintype m] [DecidableEq m] {B : ArithmeticSystem 2 C.star.U.H m}
    (M : AntiMarking P.curve P.flip B) {t : C.star.U.H.Mark}
    (ht : (Sp.map C.star.loc.ψ).pt (C.star.U.H.seat (C.star.U.H.loc t)) = (a.j ε).val)

def markedMinus (ha : A.Comm A P.flip F.flip) :
    (m → ℚ) ≃ₗ[ℚ] minusSpace (F.exchange a) (F.exchange_proj a) ε :=
  (M.coord t).trans (F.readMinus a A ht ha)

theorem log_marked [StiffGeometry]
    {D N : Set (F.disk a)} {V : Set ℂ} {U : Corners (F.proj a) (F.exchange a) D N}
    (R : U.Comparison V ε) (γ : Path (C.star.U.H.loc t) (C.star.U.H.loc t))
    (hr : ∀ i, (Sp.map C.star.loc.ψ).pt (C.star.U.H.seat (γ i)) = (a.j (spin ε i)).val)
    (v : m → ℚ) :
    F.markedMinus (P := P) (B := B) (t := t) (ε := ε) a A M ht ha (((B.betti t t (.mk γ)).val - 1) *ᵥ v) =
      R.logMinus (F.exchange_proj a) (F.markedMinus (P := P) (B := B) (t := t) (ε := ε) a A M ht ha v) := by
  let y := (M.coord t v).val
  let w := (B.betti t t (.mk γ)).val *ᵥ v
  let z := (M.coord t w).val
  let k := F.readStar (P := P) (x := C.star.U.H.loc t) (t := (ε:ℂ)) A a ht
  let l := F.diskBetti (P := P) (x := C.star.U.H.loc t) (ε := ε) a A ht
  have lk (r) : l (k r) = r := F.disk_read (P := P) (x := C.star.U.H.loc t) (ε := ε) a A ht r
  have move : P.stiff.tr ℚ 1 (.mk γ) y = z := M.coord_tr P.stiff t t γ v
  have eq : P.stiff.tr ℚ 1 (.mk γ) (l (k y)) = l (R.T (k y)) :=
    F.diskTrack (P := P) (x := C.star.U.H.loc t) (ε := ε) a A γ ht hr
      ((R.tr (k y) (R.T (k y))).mpr rfl)
  have tr : k z = R.T (k y) := l.injective ((lk z).trans (move.symm.trans
    ((congrArg (P.stiff.tr ℚ 1 (.mk γ)) (lk y)).symm.trans eq)))
  let b := F.markedMinus (P := P) (B := B) (t := t) (ε := ε) a A M ht ha
  have e : ((B.betti t t (.mk γ)).val - 1) *ᵥ v = w - v := by
    rw [Matrix.sub_mulVec,one_mulVec]
  refine ((congrArg b e).trans (map_sub b w v)).trans ?_
  exact Subtype.ext (congrArg (· - k y) tr)

end JSP1045.Prym.WholeCover
#print axioms JSP1045.Prym.WholeCover.log_marked
