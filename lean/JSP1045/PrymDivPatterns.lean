import JSP1045.PrymDivPotentials
import JSP1045.PrymOpenLanding

/-! A finite set of columns detecting the deleted node functions and a
column supported on the preimage of a distinguished rational point. -/
noncomputable section
set_option maxHeartbeats 260000
open scoped Classical
namespace JSP1045.Prym.NodeOrbit.Family
open AlgebraicGeometry CategoryTheory Scheme SFT Function Set TopologicalSpace
open OAI.NumberTheory.Transcendence Cell PeriodBounds.MarkedSystems
open Graph Central
variable {K : Hall} {I : Type} {X : SNC K.A}
    {z : I → (base (Sp K.A) ⟶ X.U)} {N : ℕ}
    {M : Moving X z N (Sp.pt K.a.toRingHom)} {F : Family (K := K) M}
    (D : F.CompleteSplit) (E : F.Split)
    {k : Type} [Field k] {P : SNC k}
    {T : Sp k ⟶ Sp F.a.J.A} (a : Cart T P.bar F.Z.bar)
    {t : (Sp F.a.J.A).pt ℂ} {b : (Sp k).pt ℂ}
    (hb : T.pt b = t) {V : P.bar.X.Opens}
set_option quotPrecheck false
local notation "J" => (glue D F.m.transverse.sr).an t
local notation "J'" => (glue E F.regular).an t
local notation "N₁" => (nodes (X := F.Z.bar) D F.m.transverse.sr).pt t
local notation "N₂" => (nodes (X := F.Z.U) E F.regular).pt t
local notation "p" => nodeProjection D F.m.transverse.sr t a hb
local notation "η" => algebraMap ℚ ℂ

def PotentialsAt (u : CechPair P (leftOpen P) V) (y : N₁ → ℂ) : Prop :=
  ∃ l r : P.bar.pt b → ℂ, Nonempty (ExactData P u b l r) ∧
    ∀ z, l (p z) = y z ∧ r (p z) = y z

variable (unit : ∀ x ∈ (leftOpen P ⊓ V : P.bar.X.Opens), IsUnit (a.hom.rawMap F.m.s x))
    {f : P.bar.X.Raw}

include unit in
lemma alone_node (z : N₁) (h : (p z).val.support ∈ leftOpen P) :
    (p z).val.support ∉ V :=
  fun m => node_support D F.m.transverse.sr t a hb z (unit _ ⟨h,m⟩)

include unit in
lemma marked_data (rf : P.bar.X.𝒪.RegOn (leftOpen P) f) (x : P.bar.X)
    (hx : x ∈ leftOpen P)
    (read : ∀ y : P.bar.X.pt ℂ, y.support ∈ range P.j.hom →
      ¬ IsUnit (a.hom.rawMap F.m.s y.support) → y.eval f = if y.support = x then 1 else 0)
    (given : ∃ x₁ x₂ : N₂, ∀ y₁ y₂ : P.bar.X.pt ℂ, P.bar.π.pt y₁ = b → P.bar.π.pt y₂ = b →
      a.hom.pt y₁ = (F.Z.j.an t (J' x₁)).val → a.hom.pt y₂ = (F.Z.j.an t (J' x₂)).val →
      y₁.support = x ∧ y₂.support ≠ x) :
    ∃ (χ : N₁ → ℚ) (x₁ x₂ : N₂),
      (∀ z w, J z = F.Z.j.an t (J' x₁) → J w = F.Z.j.an t (J' x₂) → χ w ≠ χ z) ∧
      PotentialsAt D a hb (anchorPair P rf V) (η ∘ χ) := by
  obtain ⟨x₁,x₂,h⟩ := given
  refine ⟨(fun z => if (p z).val.support = x then 2 else 0),x₁,x₂,?_,?_⟩
  · intro z w hz hw
    have e (i : N₁) : a.hom.pt (p i).val = (J i).val :=
      congrArg Subtype.val ((a.ptHomeo hb).apply_symm_apply _)
    obtain ⟨az,aw⟩ := h _ _ (p z).prop (p w).prop
      ((e z).trans (congrArg Subtype.val hz)) ((e w).trans (congrArg Subtype.val hw))
    simpa only [ite_eq_left az,ite_eq_right aw] using (show (0:ℚ) ≠ 2 by norm_num)
  exact marked_potential P (p) (alone_node D a hb unit) rf x hx
    (fun z u => read _ u (node_support D F.m.transverse.sr t a hb z))

include unit in
lemma deleted_data [Finite ((nodes (X := F.Z.bar) D F.m.transverse.sr).pt t)]
    {j : F.openTotal E ⟶ F.fullTotal D} [IsOpenImmersion j.hom]
    (h : Over D F.m.transverse.sr F.Z.j.hom E j.hom)
    (u : Cart T P.U F.Z.U) (sq : u.Comm a P.j F.Z.j)
    (n : ℕ) (card : Nat.card N₁ ≤ n) (cov : (range P.j.hom)ᶜ ⊆ V)
    {G : Type} (g : G → P.bar.X.Raw) (rg : ∀ i, P.bar.X.𝒪.RegOn V (g i))
    (gen : ∀ {M₀ : Type} [Finite M₀], Nat.card M₀ ≤ n →
      ∀ {r : (Sp k).pt ℂ} (v : M₀ → P.bar.pt r), Function.Injective v →
      ∀ (m : M₀ → ℂ), (∀ x, m x ≠ 0 → (v x).val.support ∈ V) →
      ∀ f : M₀ → ℂ, (∀ x, m x = 0 → f x = 0) →
      f ∈ Submodule.span ℂ (range (fun i x => m x * (v x).val.eval (g i)))) :
    ∃ β : G → N₁ → ℂ,
      (∀ χ : N₁ → ℚ, (∀ z w, J z = F.Z.j.an t (J' w) → χ z = 0) →
        η ∘ χ ∈ Submodule.span ℂ (range β)) ∧
      ∀ i, PotentialsAt D a hb (nodePair P (rg i) (leftOpen P)) (β i) := by
  refine ⟨_,removed_samples D F.m.transverse.sr t F.Z.j E h a u sq hb n card cov g gen,?_⟩
  intro i
  exact deleted_potential P (p) (alone_node D a hb unit) (rg i)

end JSP1045.Prym.NodeOrbit.Family
#print axioms JSP1045.Prym.NodeOrbit.Family.marked_data
#print axioms JSP1045.Prym.NodeOrbit.Family.deleted_data

