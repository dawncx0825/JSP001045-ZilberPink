import JSP1045.PrymPointFinite
import JSP1045.MarkFrobPoints
import JSP1045.MarkArtin

/-! Arithmetic transport of the graph part of a relative curve.
Near the identity it fixes every rational graph vector, in the
given marking of the relative first cohomology. -/
noncomputable section
namespace JSP1045.Prym
open AlgebraicGeometry CategoryTheory Matrix Module Filter Function Topology
open OAI.NumberTheory.Transcendence Cell PeriodBounds GeometricFamilies MarkedSystems
  FrobWeight Arith.Local

variable {H : Hall} {s : H.Mark} {n l : Type} [Fintype n] [DecidableEq n]
    [Fintype l] [DecidableEq l] {D U : SchFT H.A} {u : D ⟶ U}
    {m : Marking H n (Cell.pair u) 1} {Y : ArithmeticSystem 2 H n}
local notation "K" => ℚ_[2]

private lemma fix_delta [BettiMarkingLaws] [ConnectingMapLaws]
    {k : Marking H l (single D) 0} {T : ArithmeticSystem 2 H l}
    (e : m.DefinesArithmeticTransport Y) (f : k.DefinesArithmeticTransport T)
    (r : H.Route (H.loc s) (H.loc s)) (a : T.tr s s r = 1)
    (v : (Cell.pair u).HB (H.seat (H.loc s)) ℚ 1)
    (hv : forgetB _ _ _ u v = 0) :
    (Y.tr s s r).val *ᵥ (algebraMap ℚ K ∘ (m.b s).equivFun v) =
      (algebraMap ℚ K ∘ (m.b s).equivFun v) := by
  let w := δB (H.seat (H.loc s)) ℚ (singleMap u) (zero_add 1)
  let A := (m.b s).toMatrix (w ∘ k.b s)
  have E : Expresses A (w ∘ k.b s) (m.b s) := Expresses.basis ..
  have C := delta_loop (f := singleMap u) (h := zero_add 1) f e E r
  rw [a,map_one,Units.val_one,Matrix.mul_one] at C
  have fix : (Y.tr s s r).val * A.map (algebraMap ℚ K) = A.map (algebraMap ℚ K) := by
    apply Matrix.map_injective (stdEmb 2).injective
    have h : (A.map (algebraMap ℚ K)).map (stdEmb 2) = A.map (algebraMap ℚ ℂ) := by
      change A.map ((stdEmb 2).comp (algebraMap ℚ K)) = _
      rw [show (stdEmb 2).comp (algebraMap ℚ K) = algebraMap ℚ ℂ from Subsingleton.elim ..]
    dsimp only
    rw [Matrix.map_mul,h]
    exact C.symm
  obtain ⟨x,hx⟩ := (exact_δS_pullS _ _ (singleMap u) (zero_add 1) _).mp hv
  obtain ⟨z,rfl⟩ := (k.b s).equivFun.symm.surjective x
  have co : (m.b s).equivFun v = A *ᵥ z := by
    apply (m.b s).equivFun.symm.injective
    rw [LinearEquiv.symm_apply_apply,← hx,Basis.equivFun_symm_apply,Basis.equivFun_symm_apply]
    rw [map_sum]
    simp_rw [map_smul]
    exact E.mulVec z
  rw [co,show algebraMap ℚ K ∘ (A *ᵥ z) =
    (A.map (algebraMap ℚ K)) *ᵥ (algebraMap ℚ K ∘ z) from funext ((algebraMap ℚ K).map_mulVec A z),
    mulVec_mulVec,fix]

theorem fix_graph [AlgebraicGeometry.Etale D.π] [IsProjective D.π]
    (e : m.DefinesArithmeticTransport Y) (inj : Injective (H.eval s)) :
    ∀ᶠ r in 𝓝 (1 : H.Route (H.loc s) (H.loc s)),
    ∀ v : (Cell.pair u).HB (H.seat (H.loc s)) ℚ 1, forgetB _ _ _ u v = 0 →
      (Y.tr s s r).val *ᵥ (algebraMap ℚ K ∘ (m.b s).equivFun v) =
      (algebraMap ℚ K ∘ (m.b s).equivFun v) := by
  let := MarkArtin.laws
  let := MarkArtin.maps
  have stiff := BettiMarkingLaws.solid (Compatible.single (SnPair.compact D))
  obtain ⟨l,k,_⟩ := BettiMarkingLaws.lattice H stiff 0
  obtain ⟨T,f,_⟩ := BettiMarkingLaws.rod 2 stiff k
  have := IsProjective.isProper D.π
  filter_upwards [open_zeroth (D := D) f inj] with r hr
  exact fix_delta e f r hr

end JSP1045.Prym
#print axioms JSP1045.Prym.fix_graph
