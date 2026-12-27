import JSP1045.MarkHodge

/-! Displacement estimates on a marked quotient.  This permits auxiliary
summands in the arithmetic system, including a Tate line. -/
noncomputable section
namespace JSP1045
open OAI.NumberTheory.Transcendence.Groups
open OAI.AlgebraicGeometry.ZilberPink.Period
open Matrix Module

variable {n m : Type} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {X : MHS n} {Y : MHS m} {A : Matrix m n ℂ}

theorem cochar_compatible (h : X.IsHom Y A) (v : n → ℂ) :
    A *ᵥ (cocharDeriv X.mu *ᵥ v) = cocharDeriv Y.mu *ᵥ (A *ᵥ v) := by
  induction v using X.induction with
  | piece i v hv =>
    have hy : A *ᵥ v ∈ Y.piece i := h.map_piece i (Submodule.mem_map_of_mem hv)
    rw [cocharDeriv_mulVec_of_char X.mu X.regular_mu v i.1 (fun t => X.mu_mulVec t hv),
      cocharDeriv_mulVec_of_char Y.mu Y.regular_mu _ i.1 (fun t => Y.mu_mulVec t hy),mulVec_smul]
  | add v w hv hw => simp only [mulVec_add,hv,hw]

theorem quotient_eval {N : Subgroup (GL n ℂ)} {e : n → ℂ} {B K : Submodule ℂ (m → ℂ)}
    (hn : X.mt ≤ N) (h : X.IsHom Y A) (he : e ∈ X.F 0)
    (hb : Y.F 0 ≤ B) (hk : K ≤ B)
    (hq : DefinedOver ℚ {v | v - A *ᵥ e ∈ K})
    (ht : ∀ t v, v - A *ᵥ e ∈ K → (Y.action t).val *ᵥ v - A *ᵥ e ∈ K) :
    finrank ℂ ((tangent N).map (evalMod e (B.comap A.mulVecLin))) + mtRank X ≤
      orbitRank (tangent N) X.F := by
  apply evalMod_add_mtRank_le_of_coset (K := K.comap A.mulVecLin) hn he
    (fun _ hv => hb (h.map_F 0 (Submodule.mem_map_of_mem hv))) (fun _ hv => hk hv)
  · intro σ hσ v hv
    change A *ᵥ (v - e) ∈ K at hv
    rw [mulVec_sub] at hv
    change A *ᵥ (twist σ v - e) ∈ K
    have ht' : twist σ (A *ᵥ v) - A *ᵥ e ∈ K := hq σ hσ hv
    rwa [mulVec_sub,← h.rat σ hσ,← twist_matrix_mulVec,h.rat σ hσ]
  · intro t v hv
    change A *ᵥ (v - e) ∈ K at hv
    rw [mulVec_sub] at hv
    change A *ᵥ ((X.action t).val *ᵥ v - e) ∈ K
    rw [mulVec_sub,mulVec_mulVec,h.comm,← mulVec_mulVec]
    exact ht t _ hv

theorem HomologyPeriods.quotient_bound (P : HomologyPeriods m V)
    {ι : Type} {u : ι → V} {w : ι} {M : ι → MHS n} {N : Subgroup (GL n ℂ)}
    {H : Submodule ℂ V} {K : Submodule ℂ (Option m → ℂ)} {e : Option m → ℂ}
    (L : Matrix (Option m) n ℂ)
    (hL : ∀ i, (M i).IsHom (P.markedMHS (u i)) L)
    (surj : Function.Surjective L.mulVecLin)
    (hn : ∀ i, (M i).mt ≤ N)
    (he : e ∈ (P.markedMHS (u w)).F 0) (hp : pr e = 1)
    (hK : K ≤ H.comap (markedTheta P.projPeriod pr (u w)))
    (hq : DefinedOver ℚ {v | v - e ∈ K})
    (ht : ∀ t v, v - e ∈ K → ((P.markedMHS (u w)).action t).val *ᵥ v - e ∈ K) :
    finrank ℂ (Submodule.span ℂ (Set.range fun i => H.mkQ (u i - u w))) +
      mtRank (M w) ≤ orbitRank (tangent N) (M w).F := by
  have he' : e ∈ ((M w).F 0).map L.mulVecLin := by
    rw [(hL w).strictF, LinearMap.range_eq_top.mpr surj,top_inf_eq]
    exact he
  obtain ⟨v,hv,rfl⟩ := he'
  let θ := markedTheta P.projPeriod pr (u w)
  let B := H.comap θ
  have hb : (P.markedMHS (u w)).F 0 ≤ B := by
    intro z hz
    change θ z ∈ H
    rw [show θ z = 0 from LinearMap.mem_ker.mp ((P.markedMHS_F_zero _).le hz)]
    exact H.zero_mem
  let T := B.comap L.mulVecLin
  let q : ((n → ℂ) ⧸ T) →ₗ[ℂ] (V ⧸ H) := T.liftQ (H.mkQ.comp (θ.comp L.mulVecLin)) (by
    intro z hz
    exact LinearMap.mem_ker.mpr ((Submodule.Quotient.mk_eq_zero H).mpr hz))
  let R := (tangent N).map (evalMod v T)
  have hs : Submodule.span ℂ (Set.range fun i => H.mkQ (u i - u w)) ≤ R.map q := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    refine ⟨_,⟨_,mark_cocharDeriv_mem (hn i),rfl⟩,?_⟩
    change H.mkQ (θ (L *ᵥ (cocharDeriv (M i).mu *ᵥ v))) = _
    rw [cochar_compatible (hL i)]
    exact congrArg H.mkQ (mark_displacement (P.markedMHS_F_low _) (P.markedMHS_F_high _)
      (P.markedMHS_F_zero _).le (P.markedMHS_W_neg_one _).le ((P.markedMHS_F_zero _).le he) hp)
  have hr := (Submodule.finrank_mono hs).trans (Submodule.finrank_map_le q R)
  exact (Nat.add_le_add_right hr _).trans
    (quotient_eval (hn w) (hL w) hv hb hK hq ht)

end JSP1045
