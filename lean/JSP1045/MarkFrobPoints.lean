import JSP1045.MarkFrobAr
import JSP1045.MarkWeightCoordinates

/-! The image of the connecting map from H⁰ is exactly the kernel
of forgetting the marked points, also after complexification. -/
noncomputable section
namespace JSP1045.FrobWeight
open AlgebraicGeometry CategoryTheory Matrix Module
open OAI.NumberTheory.Transcendence Cell PeriodBounds GeometricFamilies MarkedSystems
open JSP1045.BettiFrame.Family

variable {n m r : Type} [Fintype n] [Fintype m] [Fintype r]
  [DecidableEq n] [DecidableEq m] [DecidableEq r]

section Betti

variable {A : Type} [CommRing A] {X Y : Cell (SchFT A)} {f : X ⟶ Y}
  {i j : ℤ} {t : (Sp A).pt ℂ} {e : i+1=j}
  {b : Basis n ℚ ((cone f).HB t ℚ j)}
  {c : Basis m ℚ (Y.HB t ℚ j)} {d : Basis r ℚ (X.HB t ℚ i)}
  {u : Matrix m n ℚ} {v : Matrix n r ℚ}

omit [DecidableEq n] [DecidableEq r] in
lemma betti_delta (hv : Expresses v (δB t ℚ f e ∘ d) b) (z : r → ℂ) :
    betti b (v.map (algebraMap ℚ ℂ) *ᵥ z) = δB t ℂ f e (betti d z) := by
  have h := (hv.mapₛₗ ((cone f).coeffB t j (algebraMap ℚ ℂ))).congr_left
    (fun l => (δS_postS (SFT.anFunctor t) ℚ f (algebraMap ℚ ℂ).toAddMonoidHom e (d l)).symm)
  simp only [betti,Fintype.linearCombination_apply,map_sum,map_smul]
  exact (h.mulVec z).symm

omit [DecidableEq n] [DecidableEq m] [DecidableEq r] in
lemma lift_delta [HBFinite]
    (hu : Expresses u (pullB t ℚ j (inCone f) ∘ b) c)
    (hv : Expresses v (δB t ℚ f e ∘ d) b)
    (x : n → ℂ) (hx : u.map (algebraMap ℚ ℂ) *ᵥ x = 0) :
    ∃ z, v.map (algebraMap ℚ ℂ) *ᵥ z = x := by
  have k : pullB t ℂ j (inCone f) (betti b x) = 0 := by
    rw [← betti_eq_of_expresses hu,hx,map_zero]
  obtain ⟨a,ha⟩ := (exact_δS_pullS (SFT.anFunctor t) ℂ f e _).mp k
  obtain ⟨z,rfl⟩ := (betti_bijective d).surjective a
  refine ⟨z,(betti_bijective b).injective ?_⟩
  rw [betti_delta hv]
  exact ha

end Betti

omit [DecidableEq m] in
lemma fixed_ker [BettiMarkingLaws] [ConnectingMapLaws] [HBFinite]
    {H : Hall} {X Y : Cell (SchFT H.A)} {f : X ⟶ Y}
    {i j : ℤ} {s : H.Mark} (e : i+1=j)
    {b : Marking H n (cone f) j}
    {c : Basis m ℚ (Y.HB (H.seat (H.loc s)) ℚ j)}
    {d : Marking H r X i}
    {R : ArithmeticSystem 2 H n} {T : ArithmeticSystem 2 H r}
    (hb : b.DefinesArithmeticTransport R) (hd : d.DefinesArithmeticTransport T)
    {u : Matrix m n ℚ}
    (hu : Expresses u (pullB (H.seat (H.loc s)) ℚ j (inCone f) ∘ b.b s) c)
    (a : H.Route (H.loc s) (H.loc s))
    (fix : (embed (T.tr s s a)).val = 1)
    (x : n → ℂ) (hx : u.map (algebraMap ℚ ℂ) *ᵥ x = 0) :
    (embed (R.tr s s a)).val *ᵥ x = x := by
  let v := (b.b s).toMatrix (δB (H.seat (H.loc s)) ℚ f e ∘ d.b s)
  have hv : Expresses v (δB (H.seat (H.loc s)) ℚ f e ∘ d.b s) (b.b s) := Expresses.basis ..
  have he := delta_loop hd hb hv a
  obtain ⟨z,rfl⟩ := lift_delta hu hv x hx
  rw [mulVec_mulVec,← he,fix,Matrix.mul_one]

end JSP1045.FrobWeight
#print axioms JSP1045.FrobWeight.fixed_ker
