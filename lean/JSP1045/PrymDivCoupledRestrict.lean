import JSP1045.PrymDivCoupledPath

/-! The marked quotient is taken only on the subobject defined by the
residue constraints. The marked projection need not vanish on the
logarithm of an arbitrary vector outside this subobject. -/
noncomputable section
namespace JSP1045.Prym.Boundary
open LinearMap Function
variable {K B C M L : Type} [Field K] [AddCommGroup B] [Module K B]
  [AddCommGroup C] [Module K C] [AddCommGroup M] [Module K M] [AddCommGroup L] [Module K L]

def inside (N : B →ₗ[K] B) (D : Submodule K B) (d : ∀ x, N x ∈ D) : D →ₗ[K] D :=
  (N.comp D.subtype).codRestrict D (fun x => d x)

variable {N : B →ₗ[K] B} {P : C →ₗ[K] C} {D : Submodule K B} {E : Submodule K C}
  (d : ∀ x, N x ∈ D) (e : ∀ x, P x ∈ E)

def embed (d : ∀ x, N x ∈ D) : Boundary (inside N D d) →ₗ[K] Boundary N :=
  boundaryMap D.subtype (fun _ => rfl)

lemma embed_inj (sq : ∀ x, N (N x) = 0) : Injective (embed d) :=
  boundaryMap_injective D.subtype (fun _ => rfl) D.subtype_injective sq

variable (A : B →ₗ[K] C) (a c : K) (scale : ∀ x, A (N x) = c • P (A x))
    (stable : ∀ x ∈ D, A x ∈ E)

def subPath (stable : ∀ x ∈ D, A x ∈ E) : D →ₗ[K] E :=
  (A.comp D.subtype).codRestrict E (fun x => stable _ x.prop)

include scale in
lemma sub_scale (x : D) :
    subPath A stable (inside N D d x) = c • inside P E e (subPath A stable x) :=
  Subtype.ext (scale x)

def subAction (scale : ∀ x, A (N x) = c • P (A x)) (stable : ∀ x ∈ D, A x ∈ E) :
    Boundary (inside N D d) →ₗ[K] Boundary (inside P E e) :=
  action (subPath A stable) a c (sub_scale d e A c scale stable)

lemma inclusion_square (u : Boundary (inside N D d)) :
    embed e (subAction d e A a c scale stable u) = action A a c scale (embed d u) := by
  obtain ⟨v,rfl⟩ := (coupled (inside N D d)).range.mkQ_surjective u
  rfl

theorem marked_square
    (ρ : D →ₗ[K] M) (τ : E →ₗ[K] L) (R : M →ₗ[K] L)
    (hn : ∀ x : D, ρ (inside N D d x) = 0) (hp : ∀ y : E, τ (inside P E e y) = 0)
    (ar : ∀ x : D, τ (subPath A stable x) = R (ρ x))
    (u : Boundary (inside N D d)) :
    topMap τ hp (subAction d e A a c scale stable u) = R (topMap ρ hn u) :=
  action_top _ a c (sub_scale d e A c scale stable) ρ τ R hn hp ar u

end JSP1045.Prym.Boundary
#print axioms JSP1045.Prym.Boundary.embed_inj
#print axioms JSP1045.Prym.Boundary.inclusion_square
#print axioms JSP1045.Prym.Boundary.marked_square
