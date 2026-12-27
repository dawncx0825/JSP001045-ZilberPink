import JSP1045.FiniteRank
import JSP1045.QuotientLeaf
import OAI.AlgebraicGeometry.ZilberPink.AG.FiberUpper

/-! Finite-to-one algebraic charts. The chart need not be an immersion. -/
noncomputable section
namespace JSP1045
open AlgebraicGeometry Set Module Matrix Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.Groups OAI.NumberTheory.Transcendence.GeometricPeriods
open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.AG
open OAI.AlgebraicGeometry.ZilberPink.Period

section Coordinates
variable {B X : Type} [Var B] [Var X] {V S : Set B} [Fact (ZLC V)] {j : B → X}
structure FiniteChart {A D : Type} [Var A] [Var D] (V : Set A) [Fact (ZLC V)]
    (j : A → D) : Prop where
  morph : Morph (V.domRestrict j)
  fibres : ∀ x, (V ∩ j ⁻¹' {x}).Finite

namespace FiniteChart

variable {T : Set B}
omit [Var B] [Var X] [Fact (ZLC V)] in
private theorem chart_image (j : B → X) (hS : S ⊆ V) :
    V.domRestrict j '' ((Subtype.val : V → B) ⁻¹' S) = j '' S := by
  ext b
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨a.val,ha,rfl⟩
  · rintro ⟨a,ha,rfl⟩
    exact ⟨⟨a,hS ha⟩,ha,rfl⟩

theorem dim (h : FiniteChart V j) (hs : S ⊆ V) :
    dimZ (zcl (j '' S)) = dimZ S := by
  rw [dimZ_zcl, ← chart_image j hs, h.morph.dimZ_image_countable zk_univ (subset_univ _)
      (fun x _ => ?_),dimZ_preimage_val,inter_eq_left.mpr hs]
  apply ((h.fibres x).countable.preimage (f := (Subtype.val : V → B))
    Subtype.val_injective).mono
  exact fun y hy => ⟨y.prop,hy.2⟩

theorem mono (h : FiniteChart V j) (ht : T ⊆ V) (hs : S ⊆ V)
    (sub : S ⊆ zcl T) : zcl (j '' S) ⊆ zcl (j '' T) := by
  rw [← chart_image j hs, ← chart_image j ht]
  apply zcl_minimal _ zc_zcl
  refine (image_mono ?_).trans (image_zcl_subset h.morph)
  rw [← imm_val.preimage_zcl_image,image_preimage_eq_inter_range,Subtype.range_val,
      inter_eq_left.mpr ht]
  exact preimage_mono sub
end FiniteChart
end Coordinates

variable {G : AGp (Sp ℂ)} (d : G.SemiData)
variable {ι κ : Type} [Fintype ι] [Fintype κ]
variable {U : Set (ι → ℂ)} {u : (ι → ℂ) → LieG G} {a : ι → ℂ} {W Y : Set (Points d)}
variable {n : Type} [Fintype n] [DecidableEq n] {N : Subgroup (GL n ℂ)} {w : LieG G}
variable {X : MHS n} {M : (ι → ℂ) → MHS n} {A : Matrix (Option (BettiFrame.Index G)) n ℂ}
variable {V W₀ : Set (κ → ℂ)} [Fact (ZLC V)]
    {j : (κ → ℂ) → Points d} {f : (ι → ℂ) → κ → ℂ}
theorem finite_chart_leaf (hj : FiniteChart V j) (ne : W₀.Nonempty)
    (cw : ZC W₀) (wv : W₀ ⊆ V) (dw : zcl (j '' W₀) = W)
    (ho : IsOpen U) (hc : IsConnected U) (ha : a ∈ U)
    (hu : ∀ s ∈ U, AnalyticAt ℂ u s) (hv : MapsTo f U V) (hy : MapsTo (j ∘ f) U Y)
    (he : ∀ s ∈ U, expG d (u s) = j (f s)) (sub : W₀ ⊆ zcl (f '' U))
    (hw : expG d w ∈ W)
    (surj : Function.Surjective A.mulVecLin)
    (hx : X.IsHom ((BettiFrame.data d).homology.markedMHS w) A)
    (hfib : ∀ s ∈ U, (M s).IsHom ((BettiFrame.data d).homology.markedMHS (u s)) A)
    (hn : X.mt ≤ N) (hm : ∀ s ∈ U, (M s).mt ≤ N)
    (cy : ZC Y) (maxi : Maximal (Atypical (torsionCoset d) Y) W)
    (hf : AnalyticOnNhd ℂ f U)
    (gain : dimZ W₀ + orbitRank (tangent N) X.F ≤
      finrank ℂ (fderiv ℂ f a).range + mtRank X) :
    zcl (f '' U) = W₀ ∧ orbitRank (tangent N) X.F ≤
      mtRank X := by
  have eq : (expG d ∘ u) '' U = j '' (f '' U) :=
    (image_congr (show EqOn (expG d ∘ u) (j ∘ f) U from fun s hs => he s hs)).trans
      (image_comp j f U)
  have hsub : W ⊆ zcl (j '' (f '' U)) := dw.symm.subset.trans
    (hj.mono hv.image_subset wv sub)
  have hzy : zcl (j '' (f '' U)) ⊆ Y :=
    zcl_minimal (by rw [← image_comp]; exact hy.image_subset) cy
  have hd : dimZ W = dimZ W₀ := by rw [← dw, hj.dim wv]
  obtain ⟨s,hs,hrk⟩ := finite_rank (k := expG d) hj.fibres ho ha (hf a ha) hu hv he
  obtain ⟨hz,hbound⟩ := quotient_leaf_rigid d ho hc hu (congrArg zcl eq) hs hw hsub surj hx hfib hn hm cy hzy maxi
    (by rw [hd]; exact gain.trans (Nat.add_le_add_right hrk _))
  have iz : ZI (f '' U) := zi_hol_image ho hc (fun t ht => holAt_iff.mpr (hf t ht))
  have de := congrArg dimZ hz
  rw [hj.dim hv.image_subset,hd] at de
  exact ⟨(iz.zcl_eq_zcl_of_dimZ ne sub de.le).symm.trans cw.zcl_eq,hbound⟩

end JSP1045
