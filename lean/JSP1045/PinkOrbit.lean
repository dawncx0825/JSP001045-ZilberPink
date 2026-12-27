import JSP1045.PinkNormal
import OAI.NumberTheory.Transcendence.MixedTate.Jets.GlobalSymmetric

/-! Projective orbit coordinates using the OpenAI symmetric product lemmas.
This concerns topological embeddings. It neither assumes nor asserts a
tangent-space immersion of the finite quotient at branch points. -/
noncomputable section
namespace JSP1045.PinkBridge
open Set Topology OAI.AlgebraicGeometry.ZilberPink Pink
open OAI.NumberTheory.Transcendence Groups Analytic MixedTate.Jets.Global
open AlgebraicGeometry PSpace
variable {D : Datum} {J K : D.Level}

theorem forget_proper (h : J.val ≤ K.val) (hs : Stable J K) :
    IsProperMap (forgetLevel h) := by
  have hq := forget_quotient h
  refine isProperMap_iff_isClosedMap_and_compact_fibers.mpr
    ⟨hq.continuous,?_,fun z => (finite_fibres h z).isCompact⟩
  intro s cs
  apply hq.isCoinducing.isClosed_preimage.mp
  have e : forgetLevel h ⁻¹' (forgetLevel h '' s) =
      ⋃ t ∈ range (shift hs), t ⁻¹' s := by
    ext w
    constructor
    · rintro ⟨z,hz,he⟩
      obtain ⟨k,rfl⟩ := (orbit_iff h hs z w).mp he
      exact mem_iUnion₂.mpr ⟨shift hs k,mem_range_self k,hz⟩
    · intro hw
      obtain ⟨_,⟨k,rfl⟩,hk⟩ := mem_iUnion₂.mp hw
      exact ⟨_,hk,(orbit_iff h hs (shift hs k w) w).mpr ⟨k,rfl⟩⟩
  rw [e]
  apply (finite_shifts hs).isClosed_biUnion
  rintro _ ⟨k,rfl⟩
  exact cs.preimage (shift_continuous hs k)

private lemma descend_embedding {A B Y : Type}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace Y]
    {q : A → B} (hq : IsQuotientMap q) (u : A → Y)
    (p : IsProperMap (rangeFactorization u)) (ker : ∀ a b, u a = u b ↔ q a = q b) :
    ∃ v : B → Y, IsEmbedding v ∧ ∀ a, v (q a) = u a := by
  choose r hr using hq.surjective
  let g := rangeFactorization u ∘ r
  have eq : g ∘ q = rangeFactorization u :=
    funext fun a => Subtype.ext ((ker _ _).mpr (hr (q a)))
  have hg : IsQuotientMap g := by
    apply IsQuotientMap.of_comp_isQuotientMap hq
    rw [eq]
    exact p.isClosedMap.isQuotientMap p.continuous rangeFactorization_surjective
  have hi : Function.Injective g := by
    intro a b hab
    have e := (ker (r a) (r b)).mp (congrArg Subtype.val hab)
    rwa [hr,hr] at e
  have he := isHomeomorph_iff_isQuotientMap_injective.mpr ⟨hg,hi⟩
  exact ⟨Subtype.val ∘ g, IsEmbedding.subtypeVal.comp (he.homeomorph g).isEmbedding,
    fun a => congrArg Subtype.val (congrFun eq a)⟩

/-- No fixed-point-free hypothesis. Repetitions in the projective orbit are allowed. -/
theorem projective_orbit {ι : Type} [Fintype ι] [DecidableEq ι]
    (h : J.val ≤ K.val) (hs : Stable J K)
    (e : Double D J → CP ι) (he : IsEmbedding e) :
    ∃ v : Double D K → CP (↥(range (shift hs)) → ι), IsEmbedding v := by
  classical
  let I := ↥(range (shift hs))
  let : Fintype I := (finite_shifts hs).fintype
  let X (a : Double D J) (i : I) := e (i.val a)
  let j : I := ⟨id,1,shift_one hs⟩
  have cont : Continuous X := by
    apply continuous_pi
    rintro ⟨_,k,rfl⟩
    exact he.continuous.comp (shift_continuous hs k)
  have hp := Symmetric.proper X cont j he.isInducing
    (fun a i => ⟨i.val a,rfl⟩)
  let R (k : K.val) (i : I) : I := ⟨i.val ∘ shift hs k,by
    obtain ⟨l,hl⟩ := i.property
    exact ⟨k*l,by rw [← hl,shift_mul]⟩⟩
  have rev (k : K.val) (i : I) : R k⁻¹ (R k i) = i := by
    apply Subtype.ext
    change (i.val ∘ shift hs k) ∘ shift hs k⁻¹ = i.val
    rw [Function.comp_assoc,shift_mul,inv_mul_cancel,shift_one,Function.comp_id]
  let P (k : K.val) : Equiv.Perm I :=
    ⟨R k,R k⁻¹,rev k,fun i => by simpa only [inv_inv] using rev k⁻¹ i⟩
  have ker (a b) : (cp.symm ∘ Symmetric.symm ∘ X) a = (cp.symm ∘ Symmetric.symm ∘ X) b ↔
      forgetLevel h a = forgetLevel h b := by
    simp only [Function.comp_apply,cp.symm.injective.eq_iff,orbit_iff h hs]
    constructor
    · intro hab
      obtain ⟨⟨_,k,rfl⟩,hk⟩ := Symmetric.separates hab j
      exact ⟨k,he.injective hk⟩
    · rintro ⟨k,rfl⟩
      exact Symmetric.perm (X b) (P k)
  obtain ⟨v,hv,_⟩ := descend_embedding (forget_quotient h) _ hp ker
  exact ⟨cp ∘ v, cp.isEmbedding.comp hv⟩

end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.forget_proper
#print axioms JSP1045.PinkBridge.projective_orbit
