import JSP1045.MarkMotion
import OAI.NumberTheory.Transcendence.Groups.Lie.Nil
import OAI.NumberTheory.Transcendence.Shared.Rank
import Mathlib.Tactic.Module

/-! Moving flags of marked extensions in a common Betti frame. -/
noncomputable section
namespace JSP1045

open OAI.NumberTheory.Transcendence.Groups
open OAI.AlgebraicGeometry.ZilberPink.Period
open Matrix Module

variable {n : Type} [Fintype n] [DecidableEq n]
variable {N : Subgroup (GL n ℂ)}
variable {F F' : ℤ → Submodule ℂ (n → ℂ)}

private theorem orbitRank_le_of_transport {g : GL n ℂ} (hg : g ∈ N)
    (hf : ∀ i v, v ∈ F i ↔ g.val *ᵥ v ∈ F' i) :
    orbitRank (tangent N) F' ≤ orbitRank (tangent N) F := by
  have sub : ((tangent N ⊓ parabolic F) : Submodule ℂ (Matrix n n ℂ)).map
      (conjMatrix g).toLinearEquiv.toLinearMap ≤ tangent N ⊓ parabolic F' := by
    rintro _ ⟨A, ⟨hA,hP⟩, rfl⟩
    refine ⟨conj_mem_lieOf hg hA, ?_⟩
    intro i v hv
    have hin : g⁻¹.val *ᵥ v ∈ F i := by
      rw [hf, mulVec_mulVec, Units.mul_inv, one_mulVec]
      exact hv
    change (g.val * A * g⁻¹.val) *ᵥ v ∈ F' i
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    exact (hf _ _).mp (hP i _ hin)
  have hm := Submodule.finrank_mono sub
  rw [(conjMatrix g).toLinearEquiv.finrank_map_eq] at hm
  have h := (parabolic F).mkQ.finrank_map_add_finrank_inf_ker (tangent N)
  have h' := (parabolic F').mkQ.finrank_map_add_finrank_inf_ker (tangent N)
  rw [Submodule.ker_mkQ] at h h'
  unfold orbitRank
  omega

/-- Conjugation transports the infinitesimal stabilizers inside N. -/
theorem orbitRank_eq_of_transport {g : GL n ℂ} (hg : g ∈ N)
    (hf : ∀ i v, v ∈ F i ↔ g.val *ᵥ v ∈ F' i) :
    orbitRank (tangent N) F = orbitRank (tangent N) F' := by
  refine le_antisymm (orbitRank_le_of_transport (N.inv_mem hg) ?_)
    (orbitRank_le_of_transport hg hf)
  intro i v
  rw [hf, mulVec_mulVec, Units.mul_inv, one_mulVec]

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {π : (n → ℂ) →ₗ[ℂ] V} {pr : (n → ℂ) →ₗ[ℂ] ℂ}

/-- The first cocharacter fixes the mark and scales its Lie quotient. -/
theorem marked_mu {M : MHS n} {θ : (n → ℂ) →ₗ[ℂ] V}
    (lo : M.F (-1) = ⊤) (hi : M.F 1 = ⊥)
    (hF : M.F 0 ≤ θ.ker) (hW : M.W (-1) ≤ pr.ker) (z : ℂˣ) (v : n → ℂ) :
    θ ((M.mu z).val *ᵥ v) = (z : ℂ)⁻¹ • θ v ∧ pr ((M.mu z).val *ᵥ v) = pr v := by
  induction v using M.induction with
  | piece i v hv =>
    by_cases h : M.piece i = ⊥
    · have he : v = 0 := by simpa [h] using hv
      simp [he]
    have ⟨⟨a,b⟩,_,c⟩ := mark_piece_bounds lo hi h
    rw [M.mu_mulVec z hv]
    rcases show i.1 = 0 ∨ i.1 = -1 by omega with p|p
    · have zero : θ v = 0 :=
        LinearMap.mem_ker.mp (hF (M.opposed.antiF p.ge (M.piece_le_F i hv)))
      simp [p, zero]
    · have zero : pr v = 0 :=
        LinearMap.mem_ker.mp (hW (M.opposed.monoW (show i.1 + i.2 ≤ -1 by omega)
          (M.piece_le_W i hv)))
      simp [p, zero]
  | add v w hv hw =>
    simp only [mulVec_add, map_add, hv.1, hw.1, hv.2, hw.2, smul_add, and_self]

private theorem marked_mu_pi {M : MHS n} {u : V}
    (lo : M.F (-1) = ⊤) (hi : M.F 1 = ⊥)
    (hF : M.F 0 ≤ (markedTheta π pr u).ker) (hW : M.W (-1) ≤ pr.ker)
    (z : ℂˣ) (v : n → ℂ) :
    π ((M.mu z).val *ᵥ v) = (z : ℂ)⁻¹ • (π v - pr v • u) + pr v • u ∧
    pr ((M.mu z).val *ᵥ v) = pr v := by
  obtain ⟨a,b⟩ := marked_mu lo hi hF hW z v
  rw [markedTheta_apply, markedTheta_apply, b] at a
  exact ⟨sub_eq_iff_eq_add.mp a,b⟩

variable {M M' : MHS n} {w y : V}

/-- In the common frame, first applying the cocharacter for `y` at 2
and then the inverse cocharacter for `w` at 2 moves the marked flag. -/
theorem marked_flag_transport
    (h : M.mt ≤ N) (h' : M'.mt ≤ N)
    (lo : M.F (-1) = ⊤) (hi : M.F 1 = ⊥)
    (hF : M.F 0 = (markedTheta π pr w).ker) (hW : M.W (-1) ≤ pr.ker)
    (lo' : M'.F (-1) = ⊤) (hi' : M'.F 1 = ⊥)
    (hF' : M'.F 0 = (markedTheta π pr y).ker) (hW' : M'.W (-1) ≤ pr.ker) :
    ∃ g ∈ N, ∀ i v, v ∈ M.F i ↔ g.val *ᵥ v ∈ M'.F i := by
  let z : ℂˣ := Units.mk0 2 (by norm_num)
  let g := M.mu z⁻¹ * M'.mu z
  have hg : g ∈ N := N.mul_mem (h (M.action_mem_mt (z⁻¹,1))) (h' (M'.action_mem_mt (z,1)))
  have eq (v : n → ℂ) :
      markedTheta π pr y (g.val *ᵥ v) = markedTheta π pr w v := by
    obtain ⟨a,b⟩ := marked_mu_pi lo hi hF.le hW z⁻¹ ((M'.mu z).val *ᵥ v)
    obtain ⟨c,d⟩ := marked_mu_pi lo' hi' hF'.le hW' z v
    rw [markedTheta_apply, markedTheta_apply, show g = _ from rfl, Units.val_mul,
      ← mulVec_mulVec, a,b,c,d, Units.val_inv_eq_inv_val, inv_inv,
      show (z : ℂ) = 2 from rfl]
    module
  refine ⟨g,hg,?_⟩
  intro i v
  rcases lt_trichotomy i 0 with hi₀|rfl|hi₀
  · have top : M.F i = ⊤ :=
      top_unique (lo ▸ M.opposed.antiF (show i ≤ -1 by omega))
    have top' : M'.F i = ⊤ :=
      top_unique (lo' ▸ M'.opposed.antiF (show i ≤ -1 by omega))
    simp [top,top']
  · rw [hF,hF',LinearMap.mem_ker,LinearMap.mem_ker,eq]
  · have bot : M.F i = ⊥ :=
      bot_unique (hi ▸ M.opposed.antiF (show 1 ≤ i by omega))
    have bot' : M'.F i = ⊥ :=
      bot_unique (hi' ▸ M'.opposed.antiF (show 1 ≤ i by omega))
    rw [bot,bot']
    simp only [Submodule.mem_bot]
    constructor
    · rintro rfl
      exact mulVec_zero _
    · intro e
      simpa only [mulVec_mulVec,Units.inv_mul,one_mulVec,mulVec_zero] using
        congrArg (fun u => g⁻¹.val *ᵥ u) e

/-- The orbit rank is independent of the mark whenever both Mumford–Tate
groups lie in N. Neither rationality nor connectedness of N is needed. -/
theorem marked_orbitRank_eq
    (h : M.mt ≤ N) (h' : M'.mt ≤ N)
    (lo : M.F (-1) = ⊤) (hi : M.F 1 = ⊥)
    (hF : M.F 0 = (markedTheta π pr w).ker) (hW : M.W (-1) ≤ pr.ker)
    (lo' : M'.F (-1) = ⊤) (hi' : M'.F 1 = ⊥)
    (hF' : M'.F 0 = (markedTheta π pr y).ker) (hW' : M'.W (-1) ≤ pr.ker) :
    orbitRank (tangent N) M.F = orbitRank (tangent N) M'.F := by
  obtain ⟨_,hg,hf⟩ := marked_flag_transport h h' lo hi hF hW lo' hi' hF' hW'
  exact orbitRank_eq_of_transport hg hf

end JSP1045

#print axioms JSP1045.orbitRank_eq_of_transport
#print axioms JSP1045.marked_flag_transport
#print axioms JSP1045.marked_orbitRank_eq
