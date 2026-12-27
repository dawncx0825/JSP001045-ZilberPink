import JSP1045.MarkFrobPanel
import JSP1045.MarkFrobWeil
import JSP1045.MarkFrobPoints
import JSP1045.MarkRail

/-! Weight detection from the absolute open and compact varieties
and the degree-zero classes of the marked source. No restriction
on the positions, multiplicities or coincidences of the sections. -/
noncomputable section
namespace JSP1045.FrobWeight

open AlgebraicGeometry CategoryTheory Matrix Module
open OAI.NumberTheory.Transcendence Cell PeriodBounds GeometricFamilies MarkedSystems
  PeriodRelations.EffectivePlaces Arith.Local

variable {H : Hall} {n m r k : Type} [Fintype n] [Fintype m] [Fintype r] [Fintype k]
  [DecidableEq n] [DecidableEq m] [DecidableEq r] [DecidableEq k]

omit [DecidableEq r] in
private lemma boundary_image {K : Type} [Field K] [CharZero K] (σ : K →+* ℂ)
    {U : Matrix m r ℚ} {G : Matrix m m K} {q : ℕ}
    (h : ∃ A : Matrix r m K, U.map (algebraMap ℚ K) * A = G - (q:K) • (1 : Matrix m m K))
    (y : m → ℂ) : ∃ z, U.map (algebraMap ℚ ℂ) *ᵥ z = G.map σ *ᵥ y - (q:ℂ) • y := by
  obtain ⟨A,hA⟩ := h
  refine ⟨A.map σ *ᵥ y,?_⟩
  have mm : (U.map (algebraMap ℚ K)).map σ = U.map (algebraMap ℚ ℂ) := by
    change U.map (σ.comp (algebraMap ℚ K)) = _
    rw [show σ.comp (algebraMap ℚ K) = algebraMap ℚ ℂ from Subsingleton.elim ..]
  have ee : (G - (q:K) • (1 : Matrix m m K)).map σ = G.map σ - (q:ℂ) • (1 : Matrix m m ℂ) := by
    ext i j
    by_cases e : i = j <;> simp [e]
  rw [mulVec_mulVec,← mm,← Matrix.map_mul,hA,ee,sub_mulVec,smul_mulVec,one_mulVec]

variable {P : SNC H.A} {D : SchFT H.A} {s : H.Mark}
    {c : Marking H m (single P.U) 1} {d : Marking H r (single P.bar) 1}
    {e : Marking H k (single D) 0}
    {U : ArithmeticSystem 2 H m} {B : ArithmeticSystem 2 H r} {T : ArithmeticSystem 2 H k}
    {u : Matrix m r ℚ} {q : ℕ}

theorem marked_frobenius [Geo.Mixed] [BettiMarkingLaws] [ConnectingMapLaws]
    [Smooth D.π] [IsProjective D.π]
    {j : D ⟶ P.U} {b : Marking H n (pair j) 1} {V : Panel 2 H n}
    (hb : b.DefinesRail V.toHodgeSystem) (hc : c.DefinesArithmeticTransport U)
    (hd : d.DefinesArithmeticTransport B) (he : e.DefinesArithmeticTransport T)
    (hu : Expresses u (pullB (H.seat (H.loc s)) ℚ 1 (singleMap P.j) ∘ d.b s) (c.b s))
    (a : H.Route (H.loc s) (H.loc s))
    (pure : PurePoly q 1 (B.tr s s a).val.charpoly)
    (boundary : ∃ A : Matrix r m ℚ_[2], u.map (algebraMap ℚ ℚ_[2]) * A =
      (U.tr s s a).val - (q:ℚ_[2]) • (1 : Matrix m m ℚ_[2]))
    (fix : T.tr s s a = 1) :
    Frobenius q (V.fiber s) (embed (V.tr s s a)) := by
  let v := (c.b s).toMatrix (pullB (H.seat (H.loc s)) ℚ 1 (inCone (singleMap j)) ∘ b.b s)
  have hv : Expresses v (pullB (H.seat (H.loc s)) ℚ 1 (inCone (singleMap j)) ∘ b.b s) (c.b s) :=
    Expresses.basis ..
  have hD : PurePoly q 1 (embed (B.tr s s a)).val.charpoly := by
    change PurePoly q 1 ((B.tr s s a).val.map (stdEmb 2)).charpoly
    rw [Matrix.charpoly_map]
    exact pure.map _
  have h0 : (embed (T.tr s s a)).val = 1 := by rw [fix,map_one,Units.val_one]
  exact frobenius_of_compact P j (H.loc s).toRingHom hv hu (hb.mhs s)
    (pull_loop hb.toDefinesArithmeticTransport hc hv a) (pull_loop hd hc hu a) hD
    (fixed_ker (i := 0) rfl hb.toDefinesArithmeticTransport he hv a h0)
    (boundary_image (stdEmb 2) boundary)

/-- A single simultaneous Frobenius test at each algebraic point.
Only absolute cohomology occurs. No relative pair occurs in this input. -/
def AbsoluteTest (P : SNC H.A) (D : SchFT H.A) : Prop :=
  ∀ (s : H.Mark) (E : IntermediateField ℚ ℂ), FiniteDimensional ℚ E →
    ∀ h : ∀ x, H.loc s x ∈ E, ∃ (σ : ℂ ≃ₐ[E] ℂ) (q : ℕ),
    let a := H.via (x := H.loc s) (y := H.loc s) σ.toAlgHom.toRingHom
      (fun x => σ.commutes ⟨_, h x⟩)
    1 < q ∧ ‖stdEmbInt 2 (H.chi 2 a).val‖ ^ 2 = (q:ℝ) ^ (-2 : ℤ) ∧
    ∃ (m r k : ℕ)
      (c : Marking H (Fin m) (single P.U) 1) (d : Marking H (Fin r) (single P.bar) 1)
      (e : Marking H (Fin k) (single D) 0)
      (U : ArithmeticSystem 2 H (Fin m)) (B : ArithmeticSystem 2 H (Fin r))
      (T : ArithmeticSystem 2 H (Fin k)) (u : Matrix (Fin m) (Fin r) ℚ),
      c.DefinesArithmeticTransport U ∧ d.DefinesArithmeticTransport B ∧
      e.DefinesArithmeticTransport T ∧
      Expresses u (pullB (H.seat (H.loc s)) ℚ 1 (singleMap P.j) ∘ d.b s) (c.b s) ∧
      PurePoly q 1 (B.tr s s a).val.charpoly ∧
      (∃ A : Matrix (Fin r) (Fin m) ℚ_[2], u.map (algebraMap ℚ ℚ_[2]) * A =
        (U.tr s s a).val - (q:ℚ_[2]) • (1 : Matrix (Fin m) (Fin m) ℚ_[2])) ∧
      T.tr s s a = 1

theorem AbsoluteTest.marked [Geo.Mixed] [BettiMarkingLaws] [ConnectingMapLaws]
    [Smooth D.π] [IsProjective D.π]
    (test : AbsoluteTest P D) {j : D ⟶ P.U}
    {b : Marking H n (pair j) 1} {V : Panel 2 H n}
    (hb : b.DefinesRail V.toHodgeSystem) : HasFrobenius V := by
  intro s E fd h
  obtain ⟨σ,q,hq,t,m,r,k,c,d,e,U,B,T,u,hc,hd,he,hu,pur,bdy,fix⟩ := test s E fd h
  exact ⟨σ,q,by exact_mod_cast hq,t,marked_frobenius hb hc hd he hu _ pur bdy fix⟩

end JSP1045.FrobWeight
#print axioms JSP1045.FrobWeight.AbsoluteTest.marked
