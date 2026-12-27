import JSP1045.PrymAntiSystem

/-! Two marked realizations of the same minus eigenspace have a
rational change of coordinates intertwining every arithmetic loop. -/
noncomputable section
set_option maxHeartbeats 230000
namespace JSP1045.Prym.AntiMarking
open AlgebraicGeometry CategoryTheory Matrix Function Module
open OAI.NumberTheory.Transcendence Cell PeriodBounds GeometricFamilies MarkedSystems
open FrobWeight Groups Arith.Local
local notation "ρ" => algebraMap ℚ ℚ_[2]

variable {H : Hall} {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {R : ArithmeticSystem 2 H n} {S : ArithmeticSystem 2 H m}

private theorem matrix_loop {X : Cell (SchFT H.A)} {r : Marking H n X 1}
    {s : Marking H m X 1} (a : r.DefinesArithmeticTransport R)
    (b : s.DefinesArithmeticTransport S) (t : H.Mark)
    (q : H.Route (H.loc t) (H.loc t)) {C : Matrix m n ℚ} (c : Expresses C (r.b t) (s.b t)) :
    C.map ρ * (R.tr _ _ q).val = (S.tr _ _ q).val * C.map ρ := by
  let := MarkArtin.laws
  let := MarkArtin.maps
  have h := pull_loop (f := 𝟙 X) (s := t) a b
    (u := C) (by rw [pullB,pullS_id];exact c) q
  apply Matrix.map_injective (stdEmb 2).injective
  have eq : (C.map ρ).map (stdEmb 2) = C.map (algebraMap ℚ ℂ) := by
    change C.map ((stdEmb 2).comp ρ) = _
    rw [show (stdEmb 2).comp ρ = algebraMap ℚ ℂ from Subsingleton.elim ..]
  simp only [Matrix.map_mul,eq]
  exact h

variable {X : SchFT H.A} {j : X ⟶ X} (M : AntiMarking X j R) (N : AntiMarking X j S)

theorem matching (s : H.Mark) :
    ∃ C : Matrix m n ℚ, Function.Bijective C.mulVec ∧
      (∀ x, N.coord s (C *ᵥ x) = M.coord s x) ∧
      ∀ q : H.Route (H.loc s) (H.loc s),
        C.map ρ * (R.tr _ _ q).val = (S.tr _ _ q).val * C.map ρ := by
  let e := (M.coord s).trans (N.coord s).symm
  let C := LinearMap.toMatrix' e.toLinearMap
  have ce (x) : C *ᵥ x = e x := LinearMap.toMatrix'_mulVec _ _
  have ok (x) : N.coord s (C *ᵥ x) = M.coord s x := by
    rw [ce];exact (N.coord s).apply_symm_apply _
  have he : C.mulVec = e := funext ce
  refine ⟨C,he.symm ▸ e.bijective,ok,fun q => ?_⟩
  let D := (N.mark.b s).toMatrix (M.mark.b s)
  have tr : Expresses D (M.mark.b s) (N.mark.b s) := Expresses.basis _ _
  have a := matrix_loop M.frame N.frame s q tr
  have co : D * M.i = N.i * C := by
    apply Matrix.mulVec_injective
    funext x
    apply (N.mark.b s).formsBasis.bijective_linearCombination.injective
    rw [← mulVec_mulVec,← mulVec_mulVec]
    have p := congrArg Subtype.val (ok x).symm
    rw [coord,coord,(M.coordinates _).choose_spec,(N.coordinates _).choose_spec] at p
    exact (tr.linearCombination _).symm.trans p
  have eq : D.map ρ * M.i.map ρ = N.i.map ρ * C.map ρ := by
    rw [← Matrix.map_mul,co,Matrix.map_mul]
  apply mat_cancel_left ((N.i.injective_mulVec_map_iff ρ).mpr N.inj)
  rw [← Matrix.mul_assoc,← eq,Matrix.mul_assoc,← M.tr s s q,← Matrix.mul_assoc,a,
    Matrix.mul_assoc,eq,← Matrix.mul_assoc, N.tr s s q,Matrix.mul_assoc]

end JSP1045.Prym.AntiMarking
#print axioms JSP1045.Prym.AntiMarking.matching
