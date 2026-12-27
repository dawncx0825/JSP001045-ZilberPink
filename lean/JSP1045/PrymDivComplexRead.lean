import JSP1045.PrymAntiJoin
import JSP1045.PrymDivProjectFormula
import JSP1045.MarkWeightCoordinates

/-! Complexification of an arithmetic anti-invariant Betti marking.
The map is expressed by the chosen basis and commutes with arbitrary
Cartesian change of chart. -/
noncomputable section
set_option maxHeartbeats 205000
namespace JSP1045.Prym.AntiMarking
open AlgebraicGeometry CategoryTheory Matrix Function Module SFT
open OAI.NumberTheory.Transcendence Cell PeriodBounds GeometricFamilies MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Coefficients
open JSP1045.BettiFrame.Family
local notation "η" => algebraMap ℚ ℂ

variable {H J : Hall} {k : Type} [Fintype k] [DecidableEq k]
    {X : SchFT H.A} {j : X ⟶ X} {Y : SchFT J.A} {l : Y ⟶ Y}
    {B : ArithmeticSystem 2 H k} (M : AntiMarking X j B)

def readC (s : H.Mark) : (k → ℂ) →ₗ[ℂ] (single X).HB (H.seat (H.loc s)) ℂ 1 :=
  (betti (M.mark.b s)).comp (M.i.map η).mulVecLin

theorem readC_rat (s : H.Mark) (x : k → ℚ) :
    M.readC s (η ∘ x) = (single X).coeffB (H.seat (H.loc s)) 1 η (M.coord s x).val := by
  rw [readC,LinearMap.comp_apply,mulVecLin_apply,← funext ((η).map_mulVec M.i x),
    coord,(M.coordinates s).choose_spec]
  simp only [betti,Fintype.linearCombination_apply,map_sum,LinearMap.map_smulₛₗ]
  rfl

theorem readC_of_cart {A : ArithmeticSystem 2 J k}
    (N : AntiMarking Y l A) (f : Pass J H) (a : Cart (Sp.map f.ψ) Y X)
    (s : J.Mark) (h : ∀ x, (N.coord s x).val = M.pulledCoord f a s x) (z : k → ℂ) :
    N.readC s z = (Along.singleCart a).pullB ℂ 1 (f.seatOfEq (f.loc_lift s).symm)
      (M.readC (f.lift s) z) := by
  let e := f.seatOfEq (f.loc_lift s).symm
  suffices N.readC s = ((Along.singleCart a).pullB ℂ 1 e).comp (M.readC (f.lift s)) from
    DFunLike.congr_fun this z
  apply (Pi.basisFun ℂ k).ext
  intro i
  have eq : Pi.basisFun ℂ k i = η ∘ (Pi.basisFun ℚ k i) := by
    funext j
    simp [Pi.basisFun_apply,Pi.single_apply,apply_ite]
  rw [eq,LinearMap.comp_apply,N.readC_rat,M.readC_rat,h]
  exact (Along.singleCart a).coeffB_pullB 1 e η _

theorem readC_deck (s : H.Mark) (x : Fin M.l → ℂ) :
    betti (M.mark.b s) ((1-M.deck).map η *ᵥ x) =
      betti (M.mark.b s) x -
      pullB (H.seat (H.loc s)) ℂ 1 (singleMap j) (betti (M.mark.b s) x) := by
  have e : (1-M.deck).map η = 1 - M.deck.map η := by
    rw [← RingHom.mapMatrix_apply,map_sub,map_one]
    rfl
  rw [e,sub_mulVec,one_mulVec,map_sub,betti_eq_of_expresses (M.represents s)]

end JSP1045.Prym.AntiMarking
#print axioms JSP1045.Prym.AntiMarking.readC_of_cart
#print axioms JSP1045.Prym.AntiMarking.readC_deck

