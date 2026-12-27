import JSP1045.GenericArea
import OAI.AlgebraicGeometry.ZilberPink.AG.QPt
import OAI.AlgebraicGeometry.ZilberPink.AG.Avoidance

/-! Spreading complex subvarieties by the Galois action. -/
noncomputable section
namespace JSP1045
open Set Topology
open OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.AG

variable {X : Type} [Var X] [QForm X] {W Z : Set X} {x y : X}

def spread (W : Set X) : Set X := zcl (⋃ σ : QGal, qconj σ '' W)

lemma conj_subset_spread (σ : QGal) : qconj σ '' W ⊆ spread W :=
  (subset_iUnion (fun τ => qconj τ '' W) σ).trans subset_zcl

lemma subset_spread : W ⊆ spread W := by
  intro x hx
  exact conj_subset_spread 1 ⟨x,hx,qconj_one x⟩

lemma spread_closed : ZC (spread W) := zc_zcl

lemma spread_defined : Defined (spread W) := by
  apply Defined.zcl
  intro σ x hx
  obtain ⟨τ,y,hy,rfl⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨σ * τ,y,hy,qconj_mul σ τ y⟩

lemma spread_min (sub : W ⊆ Z) (c : ZC Z) (d : Defined Z) : spread W ⊆ Z := by
  refine zcl_minimal (iUnion_subset fun σ => ?_) c
  rintro _ ⟨x,hx,rfl⟩
  exact d σ (sub hx)

lemma spread_generic (i : ZI W) (c : ZK W) :
    ∃ x ∈ W, GenericPoint (spread W) x := by
  let L := {T : Set X | ZC T ∧ Defined T ∧ ¬ W ⊆ T}
  have count : L.Countable := by
    apply (countable_defined_zk (X := X)).mono
    intro T h
    exact ⟨h.1.zk,h.2.1⟩
  have := count.to_subtype
  obtain ⟨x,hx,h⟩ := i.exists_avoid c (a := fun t : L => t.val)
    (fun t => t.prop.1) (fun t => t.prop.2.2)
  refine ⟨x,hx,subset_spread hx,fun T ct dt xt => spread_min ?_ ct dt⟩
  by_contra hn
  exact h ⟨T,ct,dt,hn⟩ xt

attribute [local instance high] zar

lemma GenericPoint.conj (h : GenericPoint Z x) (k : GenericPoint Z y) :
    ∃ σ : QGal, qconj σ x = y := by
  have sp {u v : X} (hu : GenericPoint Z u) (hv : GenericPoint Z v) :
      qsupp u ⤳ qsupp v := by
    apply specializes_iff_mem_closure.mpr
    exact hu.2 _ (isClosed_closure.preimage zcontinuous_qsupp)
      (defined_preimage_qsupp _) (show qsupp u ∈ closure {qsupp u} from
        subset_closure (mem_singleton _)) hv.1
  exact exists_qconj ((sp h k).antisymm (sp k h)).eq

lemma spread_irr (i : ZI W) (c : ZK W) : ZI (spread W) := by
  obtain ⟨x,hx,h⟩ := spread_generic i c
  have e : spread W = zcl (range fun σ => qconj σ x) := by
    apply Subset.antisymm
    · refine h.2 (zcl (range fun σ => qconj σ x)) zc_zcl ?_ (subset_zcl (mem_range.mpr ⟨1,qconj_one x⟩))
      apply Defined.zcl
      rintro σ _ ⟨τ,rfl⟩
      exact ⟨σ * τ,qconj_mul σ τ x⟩
    · exact zcl_minimal (range_subset_iff.mpr fun σ =>
        conj_subset_spread σ ⟨x,hx,rfl⟩) spread_closed
  rw [e]
  exact (zi_qconj_orbit x).zcl

end JSP1045
