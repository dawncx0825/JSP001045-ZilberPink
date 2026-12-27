import OAI.AlgebraicGeometry.ZilberPink.AG.LocalOps
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Dimension.Finite

/-! Zariski rank loci for a family of linear maps with regular coefficients. -/
noncomputable section
namespace JSP1045

open Set Module OAI.AlgebraicGeometry.ZilberPink.AG

variable {X E F : Type} [Var X] [AddCommGroup E] [Module ℂ E]
  [AddCommGroup F] [Module ℂ F] (A : X → E →ₗ[ℂ] F)
  (h : ∀ x v (l : F →ₗ[ℂ] ℂ), MorphAt (fun y => l (A y v)) x)

include h

/-- A maximal minor at a given point stays nonzero on a Zariski neighbourhood. -/
theorem zo_finrank_range_ge [FiniteDimensional ℂ F] (n : ℕ) :
    ZO {x | n ≤ finrank ℂ (A x).range} := by
  classical
  apply (@isOpen_iff_mem_nhds X (zar X) _).mpr
  intro x hx
  let I := Fin (finrank ℂ (A x).range)
  let b := finBasis ℂ (A x).range
  choose u hu using fun i : I => (show ∃ v, A x v = (b i : F) from (b i).prop)
  choose l hl using fun i : I => (b.coord i).exists_extend
  let M (y : X) : Matrix I I ℂ := Matrix.of (fun i j => l i (A y (u j)))
  have e : M x = 1 := by
    ext i j
    change l i (A x (u j)) = _
    rw [hu]
    have hc := DFunLike.congr_fun (hl i) (b j)
    simpa only [LinearMap.comp_apply, Submodule.subtype_apply, Basis.coord_apply,
      Basis.repr_self, Finsupp.single_apply, Matrix.one_apply, eq_comm] using hc
  have reg : Morph (fun y => (M y).det) := by
    apply morph_iff.mpr
    intro z
    simp only [Matrix.det_apply']
    exact MorphAt.finset_sum _ fun σ _ =>
      MorphAt.mul (.const _) (MorphAt.finset_prod _ fun j _ => h z (u j) (l (σ j)))
  refine mem_znhds.mpr ⟨_,?_,(show ZC ({0} : Set ℂ) from zc_singleton).compl.preimage reg,?_⟩
  · intro y hy
    have ind : LinearIndependent ℂ (fun j : I => (A y).rangeRestrict (u j)) :=
      LinearIndependent.of_comp ((LinearMap.pi l).comp (A y).range.subtype)
        (Matrix.linearIndependent_cols_of_det_ne_zero (A := M y) hy)
    exact le_trans (show n ≤ finrank ℂ (A x).range from hx)
      (by simpa only [I, Fintype.card_fin] using ind.fintype_card_le_finrank)
  · change (M x).det ≠ 0
    simp [e]

/-- Containment in a fixed subspace is cut out by the linear forms annihilating it. -/
theorem zc_range_le (D : Submodule ℂ F) :
    ZC {x | (A x).range ≤ D} := by
  have e : {x | (A x).range ≤ D} =
      ⋂ v : E, ⋂ l : F →ₗ[ℂ] ℂ, ⋂ (_ : D ≤ l.ker), {x | l (A x v) = 0} := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter]
    constructor
    · exact fun hD v l hl => hl (hD ⟨v,rfl⟩)
    · rintro hs _ ⟨v,rfl⟩
      by_contra hm
      obtain ⟨l,hn,hl⟩ := Submodule.exists_le_ker_of_notMem hm
      exact hn (hs v l hl)
  rw [e]
  exact zc_iInter fun v => zc_iInter fun l => zc_iInter fun _ =>
    zc_singleton.preimage (morph_iff.mpr (fun x => h x v l))

/-- An upper bound on the rank passes to the Zariski closure of any subset. -/
theorem finrank_range_le_zcl [FiniteDimensional ℂ F] {S : Set X} {n : ℕ}
    (hs : ∀ y ∈ S, finrank ℂ (A y).range ≤ n) {x : X} (hx : x ∈ zcl S) :
    finrank ℂ (A x).range ≤ n := by
  have sub : S ⊆ {y | n + 1 ≤ finrank ℂ (A y).range}ᶜ :=
    fun y hy => Nat.not_lt_of_ge (hs y hy)
  exact Nat.le_of_not_lt (zcl_minimal sub (zo_finrank_range_ge A h (n+1)).compl hx)

/-- A fixed target subspace containing the images on a subset also contains them
at every point of its Zariski closure. -/
theorem range_le_zcl {S : Set X} {D : Submodule ℂ F}
    (hs : ∀ y ∈ S, (A y).range ≤ D) {x : X} (hx : x ∈ zcl S) :
    (A x).range ≤ D :=
  zcl_minimal (fun y hy => hs y hy) (zc_range_le A h D) hx

end JSP1045
