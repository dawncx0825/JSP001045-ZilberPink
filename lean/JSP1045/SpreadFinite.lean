import JSP1045.Spread

/-! A countable antichain in a fibre can be recovered from its spreads.
No field of definition for the individual members is required. -/
noncomputable section
namespace JSP1045
open Set
open OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.AG

variable {X : Type} [Var X] [QForm X] {W F : Set X} {P : Set (Set X)}

theorem comp_of_spread (cf : ZC F) (cnt : P.Countable)
    (closed : ∀ T ∈ P, ZC T) (iw : ZI W) (cw : ZC W) (wf : W ⊆ F)
    (maxi : ∀ T ∈ P, W ⊆ T → T ⊆ W)
    (conj : ∀ σ : QGal, (qconj σ '' W ∩ F).Nonempty → qconj σ '' W ∈ P) :
    Comp (spread W ∩ F) W := by
  obtain ⟨U,hu,wu⟩ := iw.exists_comp (subset_inter subset_spread wf)
  suffices U ⊆ W by rwa [← wu.antisymm this] at hu
  obtain ⟨x,hx,hg⟩ := spread_generic iw cw.zk
  let L := {T : Set X | ZC T ∧ Defined T ∧ ¬ spread W ⊆ T}
  have count : L.Countable := by
    apply (countable_defined_zk (X := X)).mono
    intro T h
    exact ⟨h.1.zk,h.2.1⟩
  have := (count.union cnt).to_subtype
  by_contra hn
  have avoid : ∀ T : ↥(L ∪ P), ¬ U ⊆ T.val := by
    rintro ⟨T,h|h⟩ su
    · exact h.2.2 (spread_min (wu.trans su) h.1 h.2.1)
    · exact hn (su.trans (maxi T h (wu.trans su)))
  obtain ⟨y,hy,h⟩ := hu.zi.exists_avoid (hu.zk (spread_closed.inter cf).zk)
    (a := fun T : ↥(L ∪ P) => T.val)
    (fun T => T.prop.elim (fun h => h.1) (closed _)) avoid
  have gy : GenericPoint (spread W) y := by
    refine ⟨(hu.subset hy).1,fun T c d yt => ?_⟩
    by_contra bad
    exact h ⟨T,Or.inl ⟨c,d,bad⟩⟩ yt
  obtain ⟨σ,rfl⟩ := hg.conj gy
  have m : qconj σ x ∈ qconj σ '' W := mem_image_of_mem _ hx
  exact h ⟨_,Or.inr (conj σ ⟨_,m,(hu.subset hy).2⟩)⟩ m

theorem finite_of_spreads (cf : ZC F) (cnt : P.Countable)
    (closed : ∀ W ∈ P, ZC W) (irr : ∀ W ∈ P, ZI W) (sub : ∀ W ∈ P, W ⊆ F)
    (anti : ∀ W ∈ P, ∀ T ∈ P, W ⊆ T → T ⊆ W)
    (conj : ∀ W ∈ P, ∀ σ : QGal, (qconj σ '' W ∩ F).Nonempty → qconj σ '' W ∈ P)
    (fin : (spread '' P).Finite) : P.Finite := by
  apply (fin.biUnion fun Z _ => (components (Z ∩ F)).finite_toSet).subset
  intro W hw
  exact mem_biUnion (mem_image_of_mem spread hw) (mem_components.mpr
    (comp_of_spread cf cnt closed (irr W hw) (closed W hw) (sub W hw) (anti W hw) (conj W hw)))

end JSP1045
