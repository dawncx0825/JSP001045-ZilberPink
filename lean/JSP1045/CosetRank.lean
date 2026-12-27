import JSP1045.ExpBound
import JSP1045.OrbitMove
import JSP1045.RankDescent

/-! Comparing the dimension of torsion cosets with the supremum of marked
Mumford–Tate ranks. A common Betti frame is needed only over one irreducible
set at a time. The logarithms need not vary continuously. -/

noncomputable section
namespace JSP1045

open AlgebraicGeometry Set Module Matrix
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Groups
open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.AG
open OAI.AlgebraicGeometry.ZilberPink.Period

variable {G : AGp (Sp ℂ)} (d : G.SemiData)

/-- The indexed logarithms of U have marked Hodge structures written in a
common frame. The containing group is attained at one of the marks. -/
structure MarkedCover (r : Points d → ℕ) (U : Set (Points d)) where
  ι : Type
  n : Type
  [finite : Fintype n]
  [dec : DecidableEq n]
  u : ι → LieG G
  cover : ∀ x ∈ U, ∃ i, expG d (u i) = x
  mem : ∀ i, expG d (u i) ∈ U
  π : (n → ℂ) →ₗ[ℂ] LieG G
  pr : (n → ℂ) →ₗ[ℂ] ℂ
  M : ι → MHS n
  lo : ∀ i, (M i).F (-1) = ⊤
  hi : ∀ i, (M i).F 1 = ⊥
  flag : ∀ i, (M i).F 0 = (markedTheta π pr (u i)).ker
  weight : ∀ i, (M i).W (-1) ≤ pr.ker
  rank : ∀ i, mtRank (M i) = r (expG d (u i))
  N : Subgroup (GL n ℂ)
  le : ∀ i, (M i).mt ≤ N
  attained : ∃ i, (M i).mt = N

attribute [instance] MarkedCover.finite MarkedCover.dec

variable {d} {r : Points d → ℕ} {U W Y : Set (Points d)}

namespace MarkedCover

variable (P : MarkedCover d r U)

/-- A rational affine coset in the Betti frame, stable under the splitting
torus, with direction mapping into L under the marked period map. -/
def HasLift (i : P.ι) (L : Submodule ℂ (LieG G)) : Prop :=
  ∃ (e : P.n → ℂ) (K : Submodule ℂ (P.n → ℂ)),
    e ∈ (P.M i).F 0 ∧ P.pr e = 1 ∧
    K ≤ L.comap (markedTheta P.π P.pr (P.u i)) ∧
    DefinedOver ℚ {v | v - e ∈ K} ∧
    ∀ t v, v - e ∈ K → ((P.M i).action t).val *ᵥ v - e ∈ K

/-- Only one minimizing torsion coset is needed for W. -/
def Controls (W : Set (Points d)) : Prop :=
  ∃ (H : AddSubgroup (Points d)) (t : Points d) (L : Submodule ℂ (LieG G)),
    ZC (H : Set (Points d)) ∧
    @IsConnected _ (zar (Points d)) (H : Set (Points d)) ∧
    (∃ n : ℕ, 0 < n ∧ n • t = 0) ∧
    W ⊆ (fun x => x + t) '' (H : Set (Points d)) ∧
    dimZ (H : Set (Points d)) = cosetDim d W ∧
    (∀ x ∈ H, ∃ v ∈ L, expG d v = x) ∧
    finrank ℂ L ≤ dimZ (H : Set (Points d)) ∧
    ∀ i, expG d (P.u i) ∈ W → P.HasLift i L

theorem controls_of_subgroups
    (lift : ∀ H : AddSubgroup (Points d), ZC (H : Set (Points d)) →
      @IsConnected _ (zar (Points d)) (H : Set (Points d)) →
      ∃ L : Submodule ℂ (LieG G), (∀ x ∈ H, ∃ v ∈ L, expG d v = x) ∧
        finrank ℂ L ≤ dimZ (H : Set (Points d)) ∧
        ∀ t : Points d, (∃ n : ℕ, 0 < n ∧ n • t = 0) →
          ∀ i, expG d (P.u i) ∈ (fun x => x + t) '' (H : Set (Points d)) → P.HasLift i L)
    (W : Set (Points d)) : P.Controls W := by
  obtain ⟨_,⟨H,hc,hk,t,ht,rfl⟩,sub,dim⟩ := cosetDim_attained d W
  rw [dim_translate] at dim
  obtain ⟨L,hh,hl,he⟩ := lift H hc hk
  exact ⟨H,t,L,hc,hk,ht,sub,dim,hh,hl,fun i hi => he t ht i (sub hi)⟩

/-- The common group has the same flag-orbit dimension at every mark. -/
theorem const_rank (i j : P.ι) :
    orbitRank (tangent P.N) (P.M i).F = orbitRank (tangent P.N) (P.M j).F :=
  marked_orbitRank_eq (P.le i) (P.le j)
    (P.lo i) (P.hi i) (P.flag i) (P.weight i)
    (P.lo j) (P.hi j) (P.flag j) (P.weight j)

theorem rank_le (x : Points d) (hx : x ∈ U) (i : P.ι) :
    r x ≤ orbitRank (tangent P.N) (P.M i).F := by
  obtain ⟨j,rfl⟩ := P.cover x hx
  rw [← P.rank, P.const_rank i j]
  exact Submodule.finrank_mono (Submodule.map_mono
    (show tangent (P.M j).mt ≤ tangent P.N from lieOf_mono (P.le j)))

include P in
theorem bounded : BddAbove (r '' U) := by
  obtain ⟨i,-⟩ := P.attained
  exact ⟨_,by rintro _ ⟨x,hx,rfl⟩; exact P.rank_le x hx i⟩

theorem common_rank (i : P.ι) :
    orbitRank (tangent P.N) (P.M i).F = rankSup r U := by
  obtain ⟨j,hj⟩ := P.attained
  apply le_antisymm
  · rw [P.const_rank i j, ← hj]
    change mtRank (P.M j) ≤ _
    rw [P.rank]
    exact le_csSup P.bounded (mem_image_of_mem r (P.mem j))
  · apply csSup_le ((show U.Nonempty from ⟨_,P.mem j⟩).image r)
    rintro _ ⟨x,hx,rfl⟩
    exact P.rank_le x hx i

/-- The defect increment for the rank dominates the torsion-coset
defect increment, without a pointwise equality of the two amplitudes. -/
theorem gain (hu : ZI U) (cu : ZK U) (hw : W.Nonempty) (sub : W ⊆ U)
    (ctrl : P.Controls W) :
    cosetDim d U + rankSup r W ≤ cosetDim d W + rankSup r U := by
  obtain ⟨H,t,L,hc,hk,ht,hs,hd,hh,hl,lift⟩ := ctrl
  obtain ⟨x,hx,hx'⟩ := Nat.sSup_mem (hw.image r) (P.bounded.mono (image_mono sub))
  obtain ⟨i,rfl⟩ := P.cover x (sub hx)
  obtain ⟨e,K,he,hp,hK,hq,ha⟩ := lift i hx
  have dim := cosetDim_le_log_span d H hu cu hc hk ht L hh P.u P.cover i (sub hx) (hs hx)
  have rk := mark_span_add_mtRank_le (w := i) P.le P.lo P.hi
    (fun j => (P.flag j).le) P.weight he hp hK hq ha
  rw [P.common_rank, P.rank] at rk
  change r (expG d (P.u i)) = rankSup r W at hx'
  omega

end MarkedCover

/-- Local geometry on each closed irreducible subset of the input. It
does not prescribe a rank bound, a comparison, or a finiteness property. -/
def HasMarkedCovers (d : G.SemiData) (r : Points d → ℕ) (Y : Set (Points d)) : Prop :=
  ∀ U ⊆ Y, ZI U → ZC U →
    ∃ P : MarkedCover d r U, ∀ W ⊆ U, ZI W → ZC W → P.Controls W

namespace HasMarkedCovers

variable (h : HasMarkedCovers d r Y)
include h

theorem bounded (hy : ZI Y) (cy : ZC Y) : BddAbove (r '' Y) := by
  obtain ⟨P,-⟩ := h Y subset_rfl hy cy
  exact P.bounded

theorem gain (hy : U ⊆ Y) (hu : ZI U) (cu : ZC U)
    (sub : W ⊆ U) (hw : ZI W) (cw : ZC W) :
    cosetDim d U + rankSup r W ≤ cosetDim d W + rankSup r U := by
  obtain ⟨P,ctrl⟩ := h U hy hu cu
  exact P.gain hu cu.zk hw.nonempty sub (ctrl W sub hw cw)

theorem rank_optimal (cy : ZC Y) (ho : OptimalFor (cosetDim d) Y W) :
    OptimalFor (rankSup r) Y W := by
  refine ⟨ho.irr,ho.closed,?_⟩
  intro U hu hc hwu
  have sy : U ⊆ Y := by rw [← hc]; exact inter_subset_right
  have cu : ZC U := by rw [← hc]; exact zc_zcl.inter cy
  have hg := h.gain sy hu cu hwu.1 ho.irr (ho.zc cy)
  have lt := ho.lt U hu hc hwu
  omega

theorem maximal_rank_optimal (cy : ZC Y)
    (hm : Maximal (Atypical (torsionCoset d) Y) W) :
    OptimalFor (rankSup r) Y W :=
  h.rank_optimal cy (maximal_coset_optimal d cy hm)

theorem maximal_rank_amplitude (cy : ZC Y)
    (hm : Maximal (Atypical (torsionCoset d) Y) W) :
    OptimalFor (rankAmplitude r) Y W := by
  have ho := h.maximal_rank_optimal cy hm
  refine ⟨ho.irr,ho.closed,?_⟩
  intro U hu hc hwu
  have cu : ZC U := by rw [← hc]; exact zc_zcl.inter cy
  rw [rankAmplitude,rankAmplitude,(ho.zc cy).zcl_eq,cu.zcl_eq]
  exact ho.lt U hu hc hwu

/-- The arithmetic descent statement applies when the input has a model
over the algebraic numbers and the rank loci satisfy its hypotheses. -/
theorem maximal_defined [QForm (Points d)] {S : Set (Points d)}
    (hy : ZI Y) (cy : ZC Y) (dy : Defined Y) (hs : Y ⊆ S)
    (hl : ∀ n, CountableZCUnion {x ∈ S | r x ≤ n})
    (hi : ∀ n, Defined {x ∈ S | r x ≤ n})
    (hm : Maximal (Atypical (torsionCoset d) Y) W) : Defined W :=
  rankOptimal_defined (h.bounded hy cy) cy dy hs hl hi (h.maximal_rank_optimal cy hm)

end HasMarkedCovers

end JSP1045

#print axioms JSP1045.MarkedCover.gain
#print axioms JSP1045.HasMarkedCovers.maximal_rank_optimal
#print axioms JSP1045.HasMarkedCovers.maximal_rank_amplitude
#print axioms JSP1045.HasMarkedCovers.maximal_defined
