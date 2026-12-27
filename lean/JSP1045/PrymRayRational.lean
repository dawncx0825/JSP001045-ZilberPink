import JSP1045.PrymRayTransport

/-! For the actual anti-invariant system no deck hypothesis remains.
Exactness of the invariant-cycle comparison and compatibility with the
geometric loops can both be checked over the rational numbers. -/
noncomputable section
set_option maxHeartbeats 290000
namespace JSP1045.Prym.Ray
open Matrix Function Module OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection
local notation "K" => ℚ_[2]
local notation "ρ" => algebraMap ℚ K
local notation "Loops" => Path.Homotopic.Quotient

variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

omit [DecidableEq m] [DecidableEq n] in
theorem exact_over {i : Matrix m n ℚ} {N : Matrix m m ℚ} (h : Exact i.mulVec N.mulVec) :
    Exact (i.map ρ).mulVec (N.map ρ).mulVec := by
  apply mat_exact_iff.mpr
  symm
  refine Submodule.eq_of_le_of_finrank_eq ((mat_range_le_ker ..).mpr ?_) ?_
  · rw [← Matrix.map_mul,mat_exact_mul h,Matrix.map_zero _ (map_zero _)]
  · have hr := N.mulVecLin.finrank_range_add_finrank_ker
    have hs := (N.map ρ).mulVecLin.finrank_range_add_finrank_ker
    rw [mat_exact_iff.mp h,Module.finrank_pi] at hr
    rw [Module.finrank_pi] at hs
    change N.rank + i.rank = _ at hr
    change (N.map ρ).rank + _ = _ at hs
    change (i.map ρ).rank = _
    rw [rank_map] at hs ⊢
    exact Nat.add_left_cancel (hr.trans hs.symm)

variable [Current] {V H U : Hall} {f : Pass H V} {s : H.Mark}
    {E : Edge H.A U.A} (B : ArithmeticSystem 2 U m)
    (P : ArithmeticSystem 2 V n)

structure Test (B : ArithmeticSystem 2 U m) (X : ArithmeticSystem 2 H n) (s : H.Mark)
    (a : MarkedRay U E (H.loc s).toRingHom) (i : Matrix m n ℚ) (N : Matrix m m ℚ) : Prop where
  inertia : (B.tr _ _ a.inertia)⁻¹.val = 1 + N.map ρ
  nil : N * N = 0
  mono : Injective i.mulVec
  exactness : Exact i.mulVec N.mulVec
  geom : ∀ q : Loops (H.loc s) (H.loc s), ∃ T : Matrix m m ℚ,
    (B.tr _ _ (a.up a (H.sail q))).val = T.map ρ ∧
    i * (X.betti s s q).val = T * i

def Across (B : ArithmeticSystem 2 U m) (X : ArithmeticSystem 2 H n)
    (D : Factor H) (s : H.Mark) (a : MarkedRay U E (H.loc s).toRingHom)
    (i : Matrix m n ℚ) : Prop :=
  ∃ j : ∀ t : H.Mark, At (U := U) (H := H) E t → Matrix m n K,
    j s a = i.map ρ ∧
    (∀ t b, j t b = (move B s t a b (track s t)).val * i.map ρ) ∧
    ∀ t v b c (r : H.Route (H.loc t) (H.loc v)),
      j v c * (X.tr t v r).val =
        algebraMap ℤ_[2] K (D.tr r).val • ((move B t v b c r).val * j t b)

theorem tested (hf : f.Principal) (inj : Injective (H.eval s))
    (sc : Scalars K (sailAction P (f.lift s)))
    {a : MarkedRay U E (H.loc s).toRingHom} {i : Matrix m n ℚ} {N : Matrix m m ℚ}
    (h : Test B (P.pull f) s a i N) :
    ∃ D : Factor V, Across B (P.pull f) (D.pull f.toHom) s a i := by
  have nil : N.map ρ * N.map ρ = 0 := by
    rw [← Matrix.map_mul,h.nil,Matrix.map_zero _ (map_zero _)]
  have geom (q : Loops (H.loc s) (H.loc s)) :
      i.map ρ * ((P.pull f).tr s s (H.sail q)).val =
        (B.tr _ _ (a.up a (H.sail q))).val * i.map ρ := by
    obtain ⟨T,ht,e⟩ := h.geom q
    rw [ht,← ArithmeticSystem.map_betti]
    change i.map ρ * ((P.pull f).betti s s q).val.map ρ = _
    rw [← Matrix.map_mul,e,Matrix.map_mul]
  obtain ⟨D,eq⟩ := ray_kernel a B hf inj P sc (N.map ρ) (-1) h.inertia nil
    (fun r => by rw [Matrix.neg_mul,Matrix.mul_neg,Matrix.one_mul,Matrix.mul_one])
    (i.map ρ) ((i.injective_mulVec_map_iff _).mpr h.mono)
    (fun v => by rw [Matrix.neg_mulVec,Matrix.one_mulVec,and_iff_left rfl]
                 exact (exact_over h.exactness v).symm) geom
  exact ⟨D,propagate B _ _ s a _ eq⟩

end JSP1045.Prym.Ray
#print axioms JSP1045.Prym.Ray.tested
