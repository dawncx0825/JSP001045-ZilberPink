import OAI.AlgebraicGeometry.ZilberPink.Period.OrbitRank
import OAI.NumberTheory.Transcendence.Groups.Representation.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Ranks of flag orbits and evaluation on a marked vector. -/
noncomputable section
namespace JSP1045

open OAI.NumberTheory.Transcendence.Groups
open OAI.AlgebraicGeometry.ZilberPink.Period
open Matrix Module

variable {n : Type} [Fintype n]

/-- Evaluation at `e`, followed by the quotient by `B`. -/
def evalMod (e : n → ℂ) (B : Submodule ℂ (n → ℂ)) :
    Matrix n n ℂ →ₗ[ℂ] ((n → ℂ) ⧸ B) where
  toFun A := B.mkQ (A *ᵥ e)
  map_add' A C := by rw [add_mulVec, map_add]
  map_smul' z A := by rw [smul_mulVec, map_smul]; rfl

@[simp] theorem evalMod_eq_zero {e : n → ℂ} {B : Submodule ℂ (n → ℂ)}
    {A : Matrix n n ℂ} : evalMod e B A = 0 ↔ A *ᵥ e ∈ B :=
  Submodule.Quotient.mk_eq_zero B

/-- Evaluation factors through the tangent space of the flag orbit.
The directions coming from `g` lie in its kernel. -/
theorem evalMod_add_orbitRank_le
    {g G : Submodule ℂ (Matrix n n ℂ)} {F : ℤ → Submodule ℂ (n → ℂ)}
    {e : n → ℂ} {B : Submodule ℂ (n → ℂ)}
    (h : g ≤ G) (he : e ∈ F 0) (hB : F 0 ≤ B)
    (hg : ∀ A ∈ g, A *ᵥ e ∈ B) :
    finrank ℂ (G.map (evalMod e B)) + orbitRank g F ≤ orbitRank G F := by
  let P := parabolic F
  have hp : P ≤ (evalMod e B).ker := by
    intro A hA
    exact evalMod_eq_zero.mpr (hB (hA 0 e he))
  let L := P.liftQ (evalMod e B) hp
  let U := G.map P.mkQ
  have hr : (L.domRestrict U).range = G.map (evalMod e B) := by
    rw [LinearMap.range_domRestrict, show U = G.map P.mkQ from rfl,
      ← Submodule.map_comp]
    rfl
  have hk : g.map P.mkQ ≤ (L.domRestrict U).ker.map U.subtype := by
    rintro _ ⟨A, ha, rfl⟩
    refine ⟨⟨P.mkQ A, A, h ha, rfl⟩, ?_, rfl⟩
    exact evalMod_eq_zero.mpr (hg A ha)
  have hd := (L.domRestrict U).finrank_range_add_finrank_ker
  rw [hr] at hd
  have hm := Submodule.finrank_mono hk
  rw [Submodule.finrank_map_subtype_eq] at hm
  exact (Nat.add_le_add_left hm _).trans hd.le

variable [DecidableEq n]

/-- Adding infinitesimal motions of the mark to the Mumford–Tate orbit
costs at least the dimension detected modulo `B`. -/
theorem evalMod_add_mtRank_le {M : MHS n} {N : Subgroup (GL n ℂ)}
    {e : n → ℂ} {B : Submodule ℂ (n → ℂ)}
    (h : M.mt ≤ N) (he : e ∈ M.F 0) (hB : M.F 0 ≤ B)
    (hg : ∀ A ∈ tangent M.mt, A *ᵥ e ∈ B) :
    finrank ℂ ((tangent N).map (evalMod e B)) + mtRank M ≤ orbitRank (tangent N) M.F :=
  evalMod_add_orbitRank_le (show tangent M.mt ≤ tangent N from lieOf_mono h) he hB hg

/-- Differentiate a congruence on the marked vector at the identity. -/
theorem tangent_mulVec_mem {H : Subgroup (GL n ℂ)}
    {e : n → ℂ} {B : Submodule ℂ (n → ℂ)}
    (h : ∀ u ∈ H, u.val *ᵥ e - e ∈ B) :
    ∀ A ∈ tangent H, A *ᵥ e ∈ B := by
  rintro _ ⟨D, rfl⟩
  apply evalMod_eq_zero.mp
  change evalMod e B (D.deriv (matIncl H)) = 0
  rw [← D.deriv_map (vRegular_matIncl H), D.deriv_congr (g := fun _ => B.mkQ e), D.deriv_const]
  intro u
  change B.mkQ (u.val.val *ᵥ e) = B.mkQ e
  rw [← sub_eq_zero, ← map_sub]
  exact (Submodule.Quotient.mk_eq_zero B).mpr (h u u.property)

/-- Group-level version. Only the small group has to fix the mark modulo `B`. -/
theorem evalMod_add_mtRank_le_of_group {M : MHS n} {N : Subgroup (GL n ℂ)}
    {e : n → ℂ} {B : Submodule ℂ (n → ℂ)}
    (h : M.mt ≤ N) (he : e ∈ M.F 0) (hB : M.F 0 ≤ B)
    (hg : ∀ u ∈ M.mt, u.val *ᵥ e - e ∈ B) :
    finrank ℂ ((tangent N).map (evalMod e B)) + mtRank M ≤ orbitRank (tangent N) M.F :=
  evalMod_add_mtRank_le h he hB (tangent_mulVec_mem hg)

/-- If the splitting torus preserves a rational closed set, so does the
Mumford–Tate group. The set need not be a vector subspace. -/
theorem mt_preserves_set {M : MHS n} {S : Set (n → ℂ)}
    (hc : ZClosed S) (hq : DefinedOver ℚ S)
    (ht : ∀ t, ∀ v ∈ S, (M.action t).val *ᵥ v ∈ S) :
    ∀ u ∈ M.mt, ∀ v ∈ S, u.val *ᵥ v ∈ S := by
  let T := {u : GL n ℂ | ∀ v ∈ S, u.val *ᵥ v ∈ S}
  have tc : ZClosed T := zClosed_setOf_forall fun _ => zClosed_setOf_forall fun _ =>
    hc.preimage (regular_units_val.matrix_mulVec regular_const)
  have tq : DefinedOver ℚ T := by
    intro σ hs u hu v hv
    have hv' := hq σ.symm (.rat _) hv
    have hw := hq σ hs (hu _ hv')
    rw [twist_matrix_mulVec, twist_twist_symm] at hw
    exact hw
  have tm {u w : GL n ℂ} (hu : u ∈ T) (hw : w ∈ T) : u * w ∈ T := by
    intro v hv
    rw [Units.val_mul, ← mulVec_mulVec]
    exact hu _ (hw _ hv)
  have one : 1 ∈ T := fun v hv => by simpa using hv
  let H : Subgroup (GL n ℂ) := {
    carrier := T ∩ Inv.inv ⁻¹' T
    one_mem' := ⟨one, by change (1 : GL n ℂ)⁻¹ ∈ T; rwa [inv_one]⟩
    mul_mem' := fun {u w} hu hw => ⟨tm hu.1 hw.1, by
      change (u * w)⁻¹ ∈ T
      rw [_root_.mul_inv_rev]
      exact tm hw.2 hu.2⟩
    inv_mem' := fun {u} hu => ⟨hu.2, by
      change u⁻¹⁻¹ ∈ T
      rw [inv_inv]
      exact hu.1⟩ }
  have hH : M.mt ≤ H := by
    apply M.mt_minimal (tc.inter (tc.preimage regular_id'.inv))
    · apply tq.inter
      intro σ hs u hu
      change (twist σ u)⁻¹ ∈ T
      rw [← twist_inv]
      exact tq σ hs hu
    · intro t
      refine ⟨ht t, ?_⟩
      change (M.action t)⁻¹ ∈ T
      rw [← map_inv]
      exact ht _
  exact fun _ hu => (hH hu).1

/-- It suffices to control the Hodge torus on a rational affine coset
containing the mark. The direction of that coset may be smaller than `B`. -/
theorem evalMod_add_mtRank_le_of_coset {M : MHS n} {N : Subgroup (GL n ℂ)}
    {e : n → ℂ} {B K : Submodule ℂ (n → ℂ)}
    (h : M.mt ≤ N) (he : e ∈ M.F 0) (hB : M.F 0 ≤ B)
    (hK : K ≤ B) (hq : DefinedOver ℚ {v | v - e ∈ K})
    (ht : ∀ t v, v - e ∈ K → (M.action t).val *ᵥ v - e ∈ K) :
    finrank ℂ ((tangent N).map (evalMod e B)) + mtRank M ≤ orbitRank (tangent N) M.F := by
  have hc : ZClosed {v | v - e ∈ K} :=
    (regular_id.sub regular_const).vPi.zClosed_mem K
  apply evalMod_add_mtRank_le_of_group h he hB
  intro u hu
  exact hK (mt_preserves_set hc hq ht u hu e (by simp))

end JSP1045

#print axioms JSP1045.evalMod_add_orbitRank_le
#print axioms JSP1045.evalMod_add_mtRank_le
#print axioms JSP1045.evalMod_add_mtRank_le_of_group
#print axioms JSP1045.evalMod_add_mtRank_le_of_coset
