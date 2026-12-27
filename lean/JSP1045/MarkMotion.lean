import JSP1045.FlagRank
import OAI.NumberTheory.Transcendence.Groups.Hodge.Action
import OAI.NumberTheory.Transcendence.Groups.Lie.Cochar

/-! The differential of the first Hodge cocharacter recovers the displacement
of the logarithm of a marked point. The argument uses the Hodge and weight
filtrations of a one-motive in a common Betti frame. -/

noncomputable section
namespace JSP1045

open OAI.NumberTheory.Transcendence.Groups
open OAI.AlgebraicGeometry.ZilberPink.Period
open Matrix Module

variable {n : Type}
variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- The period map in a fixed frame, with `pr` the coefficient of the mark. -/
def markedTheta (π : (n → ℂ) →ₗ[ℂ] V) (pr : (n → ℂ) →ₗ[ℂ] ℂ) (u : V) :
    (n → ℂ) →ₗ[ℂ] V :=
  π - pr.smulRight u

@[simp] theorem markedTheta_apply (π : (n → ℂ) →ₗ[ℂ] V)
    (pr : (n → ℂ) →ₗ[ℂ] ℂ) (u : V) (v : n → ℂ) :
    markedTheta π pr u v = π v - pr v • u := rfl

variable [Fintype n] [DecidableEq n]

/-- Only the two Hodge columns 0 and -1 occur. -/
theorem mark_piece_bounds {M : MHS n} (lo : M.F (-1) = ⊤) (hi : M.F 1 = ⊥)
    {i : ℤ × ℤ} (h : M.piece i ≠ ⊥) :
    (-1 ≤ i.1 ∧ i.1 < 1) ∧ (-1 ≤ i.2 ∧ i.2 < 1) := by
  have hlo : conjSub (M.F (-1)) = ⊤ := by rw [lo, OrderIso.map_top]
  have hhi : conjSub (M.F 1) = ⊥ := by rw [hi, OrderIso.map_bot]
  exact ⟨M.opposed.piece_fst_mem lo hi h,
    M.opposed.swap.piece_fst_mem hlo hhi (mt (M.opposed.swap_piece_eq_bot i.1 i.2).mp h)⟩

/-- On the Lie quotient the first Hodge cocharacter has weight -1.
On the mark it has weight zero. -/
theorem mark_cocharDeriv {M : MHS n} {θ : (n → ℂ) →ₗ[ℂ] V}
    {pr : (n → ℂ) →ₗ[ℂ] ℂ}
    (lo : M.F (-1) = ⊤) (hi : M.F 1 = ⊥)
    (hF : M.F 0 ≤ θ.ker) (hW : M.W (-1) ≤ pr.ker) (v : n → ℂ) :
    θ (cocharDeriv M.mu *ᵥ v) = - θ v ∧ pr (cocharDeriv M.mu *ᵥ v) = 0 := by
  induction v using M.induction with
  | piece i v hv =>
    by_cases h : M.piece i = ⊥
    · have he : v = 0 := by simpa [h] using hv
      simp [he]
    have ⟨⟨a,b⟩,_,c⟩ := mark_piece_bounds lo hi h
    have d := cocharDeriv_mulVec_of_char M.mu M.regular_mu v i.1 (fun t => M.mu_mulVec t hv)
    rw [d]
    rcases show i.1 = 0 ∨ i.1 = -1 by omega with p|p
    · have zero : θ v = 0 :=
        LinearMap.mem_ker.mp (hF (M.opposed.antiF p.ge (M.piece_le_F i hv)))
      simp [p, zero]
    · have zero : pr v = 0 :=
        LinearMap.mem_ker.mp (hW (M.opposed.monoW (show i.1 + i.2 ≤ -1 by omega)
          (M.piece_le_W i hv)))
      simp [p, zero]
  | add v w hv hw =>
    simp only [mulVec_add, map_add, hv.1, hw.1, hv.2, hw.2, neg_add, add_zero, and_self]

theorem mark_cocharDeriv_mem {M : MHS n} {N : Subgroup (GL n ℂ)} (h : M.mt ≤ N) :
    cocharDeriv M.mu ∈ tangent N :=
  cocharDeriv_mem M.mu M.regular_mu (fun t => h (M.action_mem_mt (t,1)))

/-- Evaluating the moving cocharacter at a fixed lift of the unit gives
the difference of the two logarithms in the fixed Lie quotient. -/
theorem mark_displacement {M : MHS n} {π : (n → ℂ) →ₗ[ℂ] V}
    {pr : (n → ℂ) →ₗ[ℂ] ℂ} {u w : V} {e : n → ℂ}
    (lo : M.F (-1) = ⊤) (hi : M.F 1 = ⊥)
    (hF : M.F 0 ≤ (markedTheta π pr u).ker) (hW : M.W (-1) ≤ pr.ker)
    (he : e ∈ (markedTheta π pr w).ker) (hp : pr e = 1) :
    markedTheta π pr w (cocharDeriv M.mu *ᵥ e) = u - w := by
  obtain ⟨h,k⟩ := mark_cocharDeriv lo hi hF hW e
  have hw : π e = w := by
    simpa [LinearMap.mem_ker, hp, sub_eq_zero] using he
  simpa [hp,k,hw,neg_sub] using h

/-- A single group containing all the Mumford–Tate groups sees every
logarithmic displacement modulo `H`. The rational coset at `w` accounts for
the contribution of the Mumford–Tate group at that point. -/
theorem mark_span_add_mtRank_le {Y : Type*} {M : Y → MHS n} {u : Y → V} {w : Y}
    {N : Subgroup (GL n ℂ)} {H : Submodule ℂ V} {K : Submodule ℂ (n → ℂ)}
    {π : (n → ℂ) →ₗ[ℂ] V} {pr : (n → ℂ) →ₗ[ℂ] ℂ} {e : n → ℂ}
    (h : ∀ y, (M y).mt ≤ N)
    (lo : ∀ y, (M y).F (-1) = ⊤) (hi : ∀ y, (M y).F 1 = ⊥)
    (hF : ∀ y, (M y).F 0 ≤ (markedTheta π pr (u y)).ker)
    (hW : ∀ y, (M y).W (-1) ≤ pr.ker)
    (he : e ∈ (M w).F 0) (hp : pr e = 1)
    (hK : K ≤ H.comap (markedTheta π pr (u w)))
    (hq : DefinedOver ℚ {v | v - e ∈ K})
    (ht : ∀ t v, v - e ∈ K → ((M w).action t).val *ᵥ v - e ∈ K) :
    finrank ℂ (Submodule.span ℂ (Set.range fun y => H.mkQ (u y - u w))) + mtRank (M w) ≤
      orbitRank (tangent N) (M w).F := by
  let θ := markedTheta π pr (u w)
  let B := H.comap θ
  have hB : (M w).F 0 ≤ B := by
    intro v hv
    change θ v ∈ H
    rw [show θ v = 0 from LinearMap.mem_ker.mp (hF w hv)]
    exact H.zero_mem
  let q : ((n → ℂ) ⧸ B) →ₗ[ℂ] (V ⧸ H) := B.liftQ (H.mkQ.comp θ) (by
    intro v hv
    exact LinearMap.mem_ker.mpr ((Submodule.Quotient.mk_eq_zero H).mpr hv))
  let R := (tangent N).map (evalMod e B)
  have hs : Submodule.span ℂ (Set.range fun y => H.mkQ (u y - u w)) ≤ R.map q := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨y, rfl⟩
    refine ⟨_, ⟨_, mark_cocharDeriv_mem (h y), rfl⟩, ?_⟩
    change H.mkQ (θ (cocharDeriv (M y).mu *ᵥ e)) = _
    exact congrArg H.mkQ (mark_displacement (lo y) (hi y) (hF y) (hW y) (hF w he) hp)
  have hr := (Submodule.finrank_mono hs).trans (Submodule.finrank_map_le q R)
  exact (Nat.add_le_add_right hr _).trans
    (evalMod_add_mtRank_le_of_coset (h w) he hB hK hq ht)

end JSP1045

#print axioms JSP1045.mark_cocharDeriv
#print axioms JSP1045.mark_cocharDeriv_mem
#print axioms JSP1045.mark_displacement
#print axioms JSP1045.mark_span_add_mtRank_le
