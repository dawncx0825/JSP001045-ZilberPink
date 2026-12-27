import JSP1045.PrymAntiLift

/-! Base change of the chosen anti-invariant rational marking. The
identity is expressed using the actual Cartesian pullback in Betti H¹. -/
noncomputable section
set_option maxHeartbeats 195000
namespace JSP1045.Prym.AntiMarking
open AlgebraicGeometry CategoryTheory Matrix Function Module SFT
open OAI.NumberTheory.Transcendence Cell PeriodBounds GeometricFamilies MarkedSystems
open JSP1045.BettiFrame.Family

variable {H J : Hall} {n : Type} [Fintype n] [DecidableEq n]
    {X : SchFT H.A} {j : X ⟶ X} {Y : SchFT J.A} {k : Y ⟶ Y}
    {R : ArithmeticSystem 2 H n} (M : AntiMarking X j R)
    (f : Pass J H) (a : Cart (Sp.map f.ψ) Y X)

def pulledCoord (s : J.Mark) (x : n → ℚ) :=
  (Along.isCart_singleCart a).pullBEquiv ℚ 1 (f.seatOfEq (f.loc_lift s).symm)
    (M.coord (f.lift s) x).val

theorem cart [Smooth Y.π] [IsProjective Y.π] (ha : a.Comm a k j) :
    ∃ N : AntiMarking Y k (R.pull f), ∀ s x, (N.coord s x).val = M.pulledCoord f a s x := by
  let t := Along.singleCart a
  have ct : t.IsCart := Along.isCart_singleCart a
  have cy : Compatible (single Y) := Compatible.single (SnPair.compact Y)
  obtain ⟨m,h,fr⟩ := marked_lift M.mark f ct cy M.frame
  have lat := integral_lift M.mark f ct h M.lattice
  have deck (s : J.Mark) : Expresses M.deck
      (pullB (J.seat (J.loc s)) ℚ 1 (singleMap k) ∘ m.b s) (m.b s) := by
    let e := f.seatOfEq (f.loc_lift s).symm
    let p := t.pullB ℚ 1 e
    have eq := (Along.comm_singleCart ha).pullB ℚ 1 e
    refine ((M.represents (f.lift s)).map p).congr ?_ (h s)
    intro i
    rw [Function.comp_apply,Function.comp_apply,← h s i]
    exact (eq _).symm
  let N : AntiMarking Y k (R.pull f) :=
    ⟨M.l,M.full.pull f,m,lat,fr,M.deck,deck,M.i,M.inj,M.image,
      fun s t p => M.tr _ _ (f.sendLift s t p)⟩
  refine ⟨N,fun s x => ?_⟩
  rw [pulledCoord,coord,coord,(N.coordinates s).choose_spec,(M.coordinates _).choose_spec]
  simp only [Fintype.linearCombination_apply,map_sum,map_smul]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg ((M.i *ᵥ x) i • ·) (h s i).symm

end JSP1045.Prym.AntiMarking
#print axioms JSP1045.Prym.AntiMarking.cart
