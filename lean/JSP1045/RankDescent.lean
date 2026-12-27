import OAI.AlgebraicGeometry.ZilberPink.AG.QPt
import OAI.AlgebraicGeometry.ZilberPink.Transfer.Optimality

/-! Galois descent for countable unions of algebraic rank loci and their optima. -/
noncomputable section
namespace JSP1045

open Set OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.AG

variable {X : Type} [Var X] {S Y Z : Set X}

/-- Countable unions may be empty. The individual pieces need not be defined
over the algebraic numbers. -/
def CountableZCUnion (S : Set X) : Prop :=
  ∃ C : Set (Set X), C.Countable ∧ (∀ W ∈ C, ZC W) ∧ ⋃₀ C = S

variable [QForm X]

/-- The locus over the algebraic numbers of a complex point. -/
def qLocus (x : X) : Set X := qsupp ⁻¹' closure {qsupp x}

theorem qLocus_closed (x : X) : ZC (qLocus x) :=
  zc_preimage_qsupp.mpr isClosed_closure

theorem qLocus_defined (x : X) : Defined (qLocus x) :=
  defined_preimage_qsupp _

theorem qLocus_irreducible (x : X) : ZI (qLocus x) :=
  zi_preimage_qsupp.mpr isIrreducible_singleton.closure

theorem mem_qLocus (x : X) : x ∈ qLocus x :=
  show qsupp x ∈ closure {qsupp x} from subset_closure rfl

/-- Countable avoidance on the locus of x gives another point over the
same scheme point, hence a conjugate of x. This forces the entire locus
into one of the given closed pieces. -/
theorem qLocus_subset_piece {C : Set (Set X)} (hc : C.Countable)
    (hz : ∀ W ∈ C, ZC W) (hd : Defined (⋃₀ C)) {x : X} (hx : x ∈ ⋃₀ C) :
    ∃ W ∈ C, qLocus x ⊆ W := by
  let P := {p : (qmodel X).X // qsupp x ∉ closure {p}}
  let F : C ⊕ P → Set X := Sum.elim Subtype.val (fun p => qsupp ⁻¹' closure {p.val})
  have : Countable C := hc.to_subtype
  have hF : ∀ i, ZC (F i) := by
    rintro (W | p)
    · exact hz W W.property
    · exact zc_preimage_qsupp.mpr isClosed_closure
  have covers : qLocus x ⊆ ⋃ i, F i := by
    intro y hy
    by_cases h : qsupp x ∈ closure {qsupp y}
    · have e : qsupp x = qsupp y :=
        ((specializes_iff_mem_closure.mpr hy).antisymm
          (specializes_iff_mem_closure.mpr h)).eq
      obtain ⟨σ,rfl⟩ := exists_qconj e
      obtain ⟨W,hW,hw⟩ := mem_sUnion.mp (hd σ hx)
      exact mem_iUnion.mpr ⟨.inl ⟨W,hW⟩,hw⟩
    · exact mem_iUnion.mpr ⟨.inr ⟨qsupp y,h⟩,show qsupp y ∈ closure {qsupp y} from
        subset_closure rfl⟩
  obtain ⟨i,hi⟩ := (qLocus_irreducible x).subset_iUnion_countable
    (qLocus_closed x).zk hF covers
  rcases i with W | p
  · exact ⟨W,W.property,hi⟩
  · exact (p.property (hi (mem_qLocus x))).elim

/-- A conjugation-invariant countable union of closed sets is a countable
union of irreducible closed sets defined over the algebraic numbers. -/
theorem CountableZCUnion.descend (hs : CountableZCUnion S) (hd : Defined S) :
    ∃ C : Set (Set X), C.Countable ∧ (∀ W ∈ C, ZC W ∧ ZI W ∧ Defined W) ∧ ⋃₀ C = S := by
  obtain ⟨D,hD,hz,rfl⟩ := hs
  refine ⟨{W | ZC W ∧ ZI W ∧ Defined W ∧ W ⊆ ⋃₀ D},
    ?_,
    fun W h => ⟨h.1,h.2.1,h.2.2.1⟩, ?_⟩
  · apply (countable_defined_zk (X := X)).mono
    exact fun W h => ⟨h.1.zk,h.2.2.1⟩
  apply Subset.antisymm (sUnion_subset fun _ h => h.2.2.2)
  intro x hx
  obtain ⟨W,hW,h⟩ := qLocus_subset_piece hD hz hd hx
  exact mem_sUnion.mpr ⟨qLocus x,⟨qLocus_closed x,qLocus_irreducible x,
    qLocus_defined x,h.trans (subset_sUnion_of_mem hW)⟩,mem_qLocus x⟩

/-- Supremum of the pointwise ranks, without any smoothness assumption. -/
def rankSup (r : X → ℕ) (W : Set X) : ℕ := sSup (r '' W)

omit [QForm X] in
private theorem rankCover_piece {r : X → ℕ} {C : Set (Set X)}
    (hb : BddAbove (r '' Z)) (hz : ZI Z) (hk : ZK Z) (hs : Z ⊆ S)
    (hC : C.Countable) (hc : ∀ W ∈ C, ZC W)
    (he : ⋃₀ C = {x ∈ S | r x ≤ rankSup r Z}) :
    ∃ W ∈ C, Z ⊆ W ∧ ∀ x ∈ W, r x ≤ rankSup r Z := by
  have sub : Z ⊆ ⋃ W : C, W.val := by
    intro x hx
    have hx' : x ∈ ⋃₀ C := by
      rw [he]
      exact ⟨hs hx,le_csSup hb (mem_image_of_mem r hx)⟩
    obtain ⟨W,hw,h⟩ := mem_sUnion.mp hx'
    exact mem_iUnion.mpr ⟨⟨W,hw⟩,h⟩
  have : Countable C := hC.to_subtype
  obtain ⟨W,hsub⟩ := hz.subset_iUnion_countable hk (fun W : C => hc W W.property) sub
  refine ⟨W,W.property,hsub,?_⟩
  intro x hx
  have h : x ∈ ⋃₀ C := mem_sUnion.mpr ⟨W,W.property,hx⟩
  rw [he] at h
  exact h.2

/-- An optimum has to be a component of the intersection with one closed
piece of the rank locus at its own rank. It suffices to know the rank
loci on a fixed ambient set S containing Y. -/
theorem rankOptimal_defined {r : X → ℕ}
    (hb : BddAbove (r '' Y)) (hy : ZC Y) (dy : Defined Y) (hYS : Y ⊆ S)
    (hl : ∀ n, CountableZCUnion {x ∈ S | r x ≤ n})
    (hi : ∀ n, Defined {x ∈ S | r x ≤ n})
    (ho : OptimalFor (rankSup r) Y Z) : Defined Z := by
  obtain ⟨C,hC,hW,he⟩ := (hl (rankSup r Z)).descend (hi _)
  obtain ⟨W,hw,hsub,hbound⟩ := rankCover_piece (hb.mono (image_mono ho.subset))
    ho.irr (ho.zc hy).zk (ho.subset.trans hYS) hC (fun W hw => (hW W hw).1) he
  obtain ⟨U,hU,hZU⟩ := ho.irr.exists_comp (subset_inter ho.subset hsub)
  have hUY : U ⊆ Y := hU.subset.trans inter_subset_left
  have hr : rankSup r U ≤ rankSup r Z := by
    apply csSup_le (hU.nonempty.image r)
    rintro _ ⟨x,hx,rfl⟩
    exact hbound x (hU.subset hx).2
  suffices e : Z = U by
    rw [e]
    exact hU.defined (dy.inter (hW W hw).2.2)
  by_contra ne
  have hc := hU.zc (hy.inter (hW W hw).1)
  have ht := ho.lt U hU.zi (by rw [hc.zcl_eq, inter_eq_left.mpr hUY]) (hZU.ssubset_of_ne ne)
  have hm := dimZ_mono hZU
  omega

/-- Closure-invariant amplitude for use with the upstream optimality API.
A raw supremum on arbitrary dense, nonconstructible sets need not be stable. -/
def rankAmplitude (r : X → ℕ) (W : Set X) : ℕ := rankSup r (zcl W)

omit [QForm X] in
theorem rankAmplitude_stable (r : X → ℕ) : ClosureInvariant (rankAmplitude r) := by
  intro W
  rw [rankAmplitude, zcl_zcl]
  rfl

omit [QForm X] in
/-- On irreducible constructible sets the two definitions agree. -/
theorem rankAmplitude_eq {r : X → ℕ} (hb : BddAbove (r '' S))
    (hl : ∀ n, CountableZCUnion {x ∈ S | r x ≤ n})
    (hz : ZI Z) (hk : ZK Z) (hs : Z ⊆ S) :
    rankAmplitude r Z = rankSup r Z := by
  obtain ⟨C,hC,hW,he⟩ := hl (rankSup r Z)
  obtain ⟨W,hw,hsub,hbound⟩ := rankCover_piece (hb.mono (image_mono hs))
    hz hk hs hC hW he
  have hu : rankSup r Z ∈ upperBounds (r '' zcl Z) := by
    rintro _ ⟨x,hx,rfl⟩
    exact hbound x (zcl_minimal hsub (hW W hw) hx)
  exact le_antisymm (csSup_le (hz.zcl.nonempty.image r) hu)
    (csSup_le_csSup ⟨_,hu⟩ (hz.nonempty.image r) (image_mono subset_zcl))

/-- Any amplitude agreeing with the supremum on closed irreducibles suffices. -/
theorem rankOptimal_defined_of_eq {r : X → ℕ} {a : Set X → ℕ}
    (hb : BddAbove (r '' Y)) (hy : ZC Y) (dy : Defined Y) (hYS : Y ⊆ S)
    (hl : ∀ n, CountableZCUnion {x ∈ S | r x ≤ n})
    (hi : ∀ n, Defined {x ∈ S | r x ≤ n})
    (he : ∀ W ⊆ Y, ZI W → ZC W → a W = rankSup r W)
    (ho : OptimalFor a Y Z) : Defined Z := by
  apply rankOptimal_defined hb hy dy hYS hl hi
  refine ⟨ho.irr,ho.closed,?_⟩
  intro W hw hc hzw
  have hs : W ⊆ Y := by rw [← hc]; exact inter_subset_right
  have hz : ZC W := by rw [← hc]; exact zc_zcl.inter hy
  rw [← he Z ho.subset ho.irr (ho.zc hy), ← he W hs hw hz]
  exact ho.lt W hw hc hzw

/-- Countability follows from descent and the countability of the ground field.
No degree bound or finiteness of the set of optima is asserted here. -/
theorem rankOptimal_countable {r : X → ℕ}
    (hb : BddAbove (r '' Y)) (hy : ZC Y) (dy : Defined Y) (hYS : Y ⊆ S)
    (hl : ∀ n, CountableZCUnion {x ∈ S | r x ≤ n})
    (hi : ∀ n, Defined {x ∈ S | r x ≤ n}) :
    {W | OptimalFor (rankSup r) Y W}.Countable := by
  apply (countable_defined_zk (X := X)).mono
  intro W (ho : OptimalFor (rankSup r) Y W)
  exact ⟨(ho.zc hy).zk,rankOptimal_defined hb hy dy hYS hl hi ho⟩

end JSP1045
