import JSP1045.PrymLocalQuotient

/-! Once the graph is fixed, any quotient of a subspace cut out by
vanishing residues is stable, as long as its kernel lies in the graph.
A single nonzero surviving marked class removes the scalar ambiguity. -/
noncomputable section
namespace JSP1045.Prym.SliceAction
open Matrix Function Filter _root_.Topology OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
local notation "K" => ℚ_[2]
local notation "Loops" => Path.Homotopic.Quotient

variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (D : Submodule K (m → K)) (β : Matrix n m K) (N : Matrix m m K)
    {k : Type} [Fintype k] (Γ : Matrix m k K)
    {H : Hall} {s : H.Mark} (X : ArithmeticSystem 2 H n)
    (A : H.Route (H.loc s) (H.loc s) →* GL m K)

theorem near (inj : Injective (H.eval s)) (hc : Continuous A)
    (sc : Scalars K (sailAction X s)) (epi : ∀ w, ∃ v ∈ D, β *ᵥ v = w)
    (geom : ∀ q : Loops (H.loc s) (H.loc s), compatible D β X A (H.sail q))
    (sub : N.mulVecLin.ker ≤ D)
    (hvar : N.mulVecLin.range ≤ Γ.mulVecLin.range)
    (ker : ∀ v ∈ D, β *ᵥ v = 0 → v ∈ Γ.mulVecLin.range)
    (conj : ∀ r, ∃ c : K, c ≠ 0 ∧ (A r).val * N = c • (N * (A r).val))
    (fix : ∀ᶠ r in 𝓝 (1 : H.Route (H.loc s) (H.loc s)), (A r).val * Γ = Γ)
    (mark : ∃ x, Γ *ᵥ x ∈ D ∧ β *ᵥ Γ *ᵥ x ≠ 0 ∧
      ∀ᶠ r in 𝓝 (1 : H.Route (H.loc s) (H.loc s)),
        (X.tr s s r).val *ᵥ β *ᵥ Γ *ᵥ x = β *ᵥ Γ *ᵥ x) :
    ∀ᶠ r in 𝓝 (1 : H.Route (H.loc s) (H.loc s)), compatible D β X A r := by
  obtain ⟨x,hx,nz,fx⟩ := mark
  filter_upwards [fix,fx] with r hr fr
  have onGraph (v : m → K) (hv : v ∈ Γ.mulVecLin.range) : (A r).val *ᵥ v = v := by
    obtain ⟨y,rfl⟩ := hv
    rw [mulVecLin_apply,mulVec_mulVec,hr]
  apply local_eq D β X A inj hc sc epi geom r
  · intro v hv
    obtain ⟨c,ne,e⟩ := conj r
    have z : c • ((A r).val *ᵥ v) - v ∈ N.mulVecLin.ker := by
      rw [LinearMap.mem_ker,mulVecLin_apply,Matrix.mulVec_sub,Matrix.mulVec_smul,
        mulVec_mulVec,← Matrix.smul_mulVec,← e,← mulVec_mulVec,onGraph (N *ᵥ v) (hvar ⟨v,rfl⟩),sub_self]
    have h := D.add_mem (sub z) hv
    rw [sub_add_cancel] at h
    exact (D.smul_mem_iff ne).mp h
  · intro v hv h
    rw [onGraph v (ker v hv h),h]
  exact ⟨_,hx,nz,onGraph _ ⟨x,rfl⟩,fr⟩

end JSP1045.Prym.SliceAction
#print axioms JSP1045.Prym.SliceAction.near
