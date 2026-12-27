import OAI.NumberTheory.Transcendence.Geo.Cycle.Chow
import OAI.NumberTheory.Transcendence.Geo.Ideal.Decompose
import OAI.NumberTheory.Transcendence.Geo.Deligne.Faithful
import OAI.NumberTheory.Transcendence.Geo.Along.Ops
import JSP1045.MarkFrobCycle

/-! Maximal points of the boundary are finite and of positive
codimension. A positive power of a semilinear automorphism of the pair
fixes each of these points. -/
noncomputable section
set_option maxHeartbeats 23000
namespace JSP1045.FrobWeight
open AlgebraicGeometry CategoryTheory TopologicalSpace
open OAI.NumberTheory.Transcendence

lemma finite_closure {X : Scheme.{0}} {s : Set X} (hs : s.Finite) (x : X) :
    x ∈ closure s ↔ ∃ y ∈ s, x ≤ y := by
  have h := hs.closure_biUnion fun y => ({y} : Set X)
  rw [Set.biUnion_of_singleton] at h
  rw [h,Set.mem_iUnion₂]
  simp only [← specializes_iff_mem_closure,exists_prop]
  rfl

lemma generic_range {A B : SchFT ℂ} (f : A.X ⟶ B.X) [IsDominant f]
    {x : B.X} (hx : IsMax x) : x ∈ Set.range f := by
  let T : Set A.X := {x | Maximal (· ∈ (⊤ : Closeds A.X)) x}
  have hT : T.Finite := SFT.finite_maximal_points (X := A) ⊤
  have h : Set.range f ⊆ closure (f '' T) := by
    rintro _ ⟨y,rfl⟩
    obtain ⟨z,hy,hz⟩ := Scheme.IdealSheafData.exists_maximal_ge
      (show y ∈ (⊤ : Closeds A.X) from trivial)
    exact (finite_closure (hT.image f) _).mpr ⟨_,⟨z,hz,rfl⟩,
      (show z ⤳ y from hy).map f.continuous⟩
  obtain ⟨z,hz,hxz⟩ := (finite_closure (hT.image f) _).mp
    (closure_minimal h isClosed_closure (f.denseRange x))
  exact ((show z ⤳ x from hxz).antisymm (hx hxz)).eq ▸ Set.image_subset_range _ _ hz

def boundary (P : SNC ℂ) : Closeds P.bar.X :=
  ⟨(Set.range P.j.hom)ᶜ,P.j.hom.isOpenEmbedding.isOpen_range.isClosed_compl⟩

def generic (P : SNC ℂ) : Set P.bar.X := {x | Maximal (· ∈ boundary P) x}

lemma generic_finite (P : SNC ℂ) : (generic P).Finite :=
  SFT.finite_maximal_points (X := P.bar) (boundary P)

lemma generic_codim (P : SNC ℂ) (x : P.bar.X) (hx : x ∈ generic P) :
    1 ≤ Order.coheight x := by
  by_contra! h
  rw [Order.lt_one_iff,Order.coheight_eq_zero] at h
  exact hx.1 (generic_range (A := P.U) (B := P.bar) P.j.hom h)

lemma generic_compl (P : SNC ℂ) :
    Set.range P.j.hom = (closure (generic P))ᶜ := by
  have h : closure (generic P) = (boundary P : Set P.bar.X) := by
    refine Set.Subset.antisymm (closure_minimal (fun _ hx => hx.1) (boundary P).isClosed)
      (fun x hx => (finite_closure (generic_finite P) _).mpr ?_)
    obtain ⟨y,hxy,hy⟩ := Scheme.IdealSheafData.exists_maximal_ge hx
    exact ⟨y,hy,hxy⟩
  rw [h]
  exact (compl_compl _).symm

lemma maps_generic {P : SNC ℂ} (f : P.bar.X ⟶ P.bar.X) [IsIso f]
    (g : P.U.X ⟶ P.U.X) [IsIso g] (h : P.j.hom ≫ f = g ≫ P.j.hom) :
    Set.MapsTo f (generic P) (generic P) := by
  have he (x : P.U.X) : f (P.j.hom x) = P.j.hom (g x) :=
    congrArg (fun a : P.U.X ⟶ P.bar.X => a x) h
  have hh (x : P.bar.X) : f x ∈ boundary P ↔ x ∈ boundary P := by
    apply not_congr
    constructor
    · rintro ⟨y,hy⟩
      obtain ⟨z,rfl⟩ := g.surjective y
      exact ⟨z,f.injective ((he z).trans hy)⟩
    · rintro ⟨y,rfl⟩
      exact ⟨g y,(he y).symm⟩
  intro x hx
  refine ⟨(hh _).mpr hx.1,?_⟩
  intro y hy hxy
  obtain ⟨z,rfl⟩ := f.surjective y
  have le : x ≤ z := f.isOpenEmbedding.isInducing.specializes_iff.mp hxy
  exact (show x ⤳ z from hx.2 ((hh _).mp hy) le).map f.continuous

lemma power_fixed {α : Type} {t : Set α} (ht : t.Finite) {f : α → α}
    (hf : Function.Injective f) (h : Set.MapsTo f t t) :
    ∃ m : ℕ, 0 < m ∧ ∀ x ∈ t, f^[m] x = x := by
  let := ht.fintype
  let u : t → t := fun x => ⟨f x,h x.property⟩
  have hu : Function.Injective u := fun _ _ e => Subtype.ext (hf (congrArg Subtype.val e))
  let a := Equiv.ofBijective u ((Finite.injective_iff_bijective).mp hu)
  have he (m : ℕ) (x : t) : (↑((a^m) x) : α) = f^[m] x := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ',Function.iterate_succ_apply',← ih]
      rfl
  refine ⟨Nat.card (Equiv.Perm t),Nat.card_pos,fun x hx => ?_⟩
  exact (he _ ⟨x,hx⟩).symm.trans (by rw [pow_card_eq_one'];rfl)

end JSP1045.FrobWeight
