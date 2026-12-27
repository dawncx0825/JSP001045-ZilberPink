import JSP1045.HeckeCosets

/-! Components of the images under genuine Hecke correspondences.
The translates need not be disjoint. Equal dimension prevents a
component from disappearing when they are put together. -/
noncomputable section
set_option maxHeartbeats 490000
namespace JSP1045.Hecke
open OAI.AlgebraicGeometry.ZilberPink AG Pink Set

theorem comp_family_iff {X I : Type} [Var X] (A : I → Set X)
    (fin : (range A).Finite) (d : ℕ)
    (hd : ∀ i Z, Comp (A i) Z → ZC Z ∧ dimZ Z = d) (W : Set X) :
    Comp (⋃ i, A i) W ↔ ∃ i, Comp (A i) W := by
  have closed (i : I) : ZC (A i) := by
    have h := zc_biUnion (a := id) (finite_comp (A i)) (fun Z hz => (hd i Z hz).1)
    change ZC (⋃ Z, ⋃ _ : Comp (A i) Z, Z) at h
    rwa [iUnion_comp] at h
  have inside {U : Set X} (hu : ZI U) (hs : U ⊆ ⋃ i, A i) : ∃ i, U ⊆ A i := by
    obtain ⟨_,⟨i,rfl⟩,h⟩ :=
      hu.subset_sUnion fin (forall_mem_range.mpr closed) hs
    exact ⟨i,h⟩
  constructor
  · intro hw
    obtain ⟨i,hi⟩ := inside hw.zi hw.subset
    exact ⟨i,hw.zi,hi,fun _ ht a b => hw.maximal ht a (b.trans (subset_iUnion A i))⟩
  · rintro ⟨i,hi⟩
    refine ⟨hi.zi,hi.subset.trans (subset_iUnion A i),?_⟩
    intro U hu hw hU
    obtain ⟨j,hj⟩ := inside hu hU
    obtain ⟨V,hv,h⟩ := hu.exists_comp hj
    have eq := hv.zi.eq_of_dimZ hi.nonempty (hd i W hi).1 (hw.trans h)
      ((hd j V hv).2.trans (hd i W hi).2.symm).le
    exact hw.antisymm (h.trans eq.symm.subset)

variable (s : Pink.System) (D : Datum) (K : D.Level)

/-- All connected image branches from a given source datum have one
dimension, independently of source level and adelic translation. -/
def UniformDimension : Prop :=
  ∀ E : Datum, ∃ d : ℕ, ∀ e : FromSub D K, e.D = E →
    ∀ z : s.S e.D e.K, dimZ (e.map s '' connectedComponent z) = d

/-- Special sets defined with a full Hecke operator on the target. -/
def DoubleSpecial (Z : Set (s.S D K)) : Prop :=
  ∃ (E : Datum) (f : E.Hom D), f.Emb ∧ ∃ r : D.P.af,
    Comp (correspondence s K r (translate s K f 1)) Z

theorem comp_correspondence_iff (spec : SpecialSpec (s.Special D K))
    (hd : UniformDimension s D K) {E : Datum} (f : E.Hom D) (hf : f.Emb) (r : D.P.af)
    (Z : Set (s.S D K)) :
    Comp (correspondence s K r (translate s K f 1)) Z ↔
      ∃ k : K.val, Comp (translate s K f (k.val * r)) Z := by
  rw [double_coset_image]
  obtain ⟨d,h⟩ := hd E
  refine comp_family_iff _ (finite_translates s K f r) d ?_ Z
  intro k W hw
  obtain ⟨e,he,ht⟩ := translate_range s K f hf (k.val * r)
  change Comp (translate s K f (k.val * r)) W at hw
  rw [ht] at hw
  have hdim := h e he
  obtain ⟨z,rfl⟩ := (comp_iff (e.map s)
    (fun z => spec.irr _ ⟨e,z,rfl⟩) (fun z => spec.closed _ ⟨e,z,rfl⟩)
    (fun x y => (hdim x).trans (hdim y).symm) W).mp hw
  exact ⟨spec.closed _ ⟨e,z,rfl⟩,hdim z⟩

theorem special_iff_double (spec : SpecialSpec (s.Special D K))
    (hd : UniformDimension s D K)
    (single : ∀ Z, s.Special D K Z ↔ ∃ e : FromSub D K, Comp (range (e.map s)) Z)
    (Z : Set (s.S D K)) :
    s.Special D K Z ↔ DoubleSpecial s D K Z := by
  rw [single]
  constructor
  · rintro ⟨e,h⟩
    refine ⟨e.D,e.f,e.emb,e.r,(comp_correspondence_iff s D K spec hd e.f e.emb e.r Z).mpr ?_⟩
    rw [range_fromSub] at h
    exact ⟨1,by simpa using h⟩
  · rintro ⟨E,f,hf,r,h⟩
    obtain ⟨k,hk⟩ := (comp_correspondence_iff s D K spec hd f hf r Z).mp h
    obtain ⟨e,_,he⟩ := translate_range s K f hf (k.val * r)
    exact ⟨e,he ▸ hk⟩

end JSP1045.Hecke

namespace JSP1045
open OAI.AlgebraicGeometry.ZilberPink AG Set

def IsCorrespondenceMixed (S : Type) [Var S] (sp : Set S → Prop) : Prop :=
  ∃ (s : Pink.System) (D : Pink.Datum) (K : D.Level) (ι : S → s.S D K),
    Imm ι ∧ ZC (range ι) ∧ ZO (range ι) ∧
    ∀ Z, sp Z ↔ Hecke.DoubleSpecial s D K (ι '' Z)

def CorrespondenceTarget : Prop :=
  ∀ (S : Type) [Var S] (sp : Set S → Prop), IsCorrespondenceMixed S sp →
    ∀ V : Set S, ZI V → ZC V → {W | Maximal (Atypical sp V) W}.Finite

theorem target_iff_correspondence (h : ∀ (s : Pink.System) (D : Pink.Datum) (K : D.Level)
    (Z : Set (s.S D K)), s.Special D K Z ↔ Hecke.DoubleSpecial s D K Z) :
    Target ↔ SemiabelianTarget ∧ CorrespondenceTarget := by
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · rintro m S v sp ⟨s,D,K,i,hi,hc,ho,hs⟩
    exact m S sp (i ⁻¹' (s.cm D K))
      ⟨s,D,K,i,hi,hc,ho,fun Z => (hs Z).trans (h s D K _).symm,rfl⟩
  · rintro m S v sp cm ⟨s,D,K,i,hi,hc,ho,hs,_⟩
    exact m S sp ⟨s,D,K,i,hi,hc,ho,fun Z => (hs Z).trans (h s D K _)⟩

/-- Pass the adjoint dimension formula through the double quotient.
This form takes the two dimension lemmas without choosing representatives
or auxiliary levels in the application. -/
theorem target_iff_operators
    (δ : ∀ E : Pink.Datum, E.X → ℕ)
    (hc : ∀ (E : Pink.Datum) (x y : E.X), δ E x = δ E y)
    (hd : ∀ (s : Pink.System) {D : Pink.Datum} {K : D.Level}
      (e : Pink.FromSub D K) (b : e.D.P.af) (x : e.D.X),
      dimZ (e.map s '' connectedComponent ((s.S e.D e.K).proj b x)) = δ e.D x)
    (hs : ∀ (s : Pink.System) (D : Pink.Datum) (K : D.Level), SpecialSpec (s.Special D K))
    (single : ∀ (s : Pink.System) (D : Pink.Datum) (K : D.Level) (Z : Set (s.S D K)),
      s.Special D K Z ↔ ∃ e : Pink.FromSub D K, Comp (range (e.map s)) Z) :
    Target ↔ SemiabelianTarget ∧ CorrespondenceTarget := by
  refine target_iff_correspondence fun s D K =>
    Hecke.special_iff_double s D K (hs s D K) ?_ (single s D K)
  intro E
  obtain ⟨x,_⟩ := E.good
  refine ⟨δ E x,?_⟩
  intro e he z
  obtain ⟨⟨b,y⟩,rfl⟩ := (s.S e.D e.K).quotient.surjective z
  subst E
  exact (hd s e b y).trans (hc e.D y x)

end JSP1045
#print axioms JSP1045.Hecke.special_iff_double
#print axioms JSP1045.target_iff_correspondence
#print axioms JSP1045.target_iff_operators
