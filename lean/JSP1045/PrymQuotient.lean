module
public import Mathlib.LinearAlgebra.Quotient.Basic
public import JSP1045.PrymRich

/-! Linear algebra for the tensor product with a rank-two degeneration.
Coordinates are top then bottom in the rank-two factor. The quotient maps
are canonical. The vector-space coordinates used in their proofs need
not respect any filtration. -/
@[expose] public section
noncomputable section

namespace JSP1045.Prym
open LinearMap Function

variable {K B C : Type} [Field K] [AddCommGroup B] [Module K B]
  [AddCommGroup C] [Module K C]

/-- The tensor logarithm when the second logarithm sends top to bottom. -/
def coupled (N : B →ₗ[K] B) : (B × B) →ₗ[K] (B × B) :=
  (N.comp (fst K B B)).prod (fst K B B + N.comp (snd K B B))

@[simp] theorem coupled_apply (N : B →ₗ[K] B) (u : B × B) :
    coupled N u = (N u.1,u.1 + N u.2) := rfl

abbrev Boundary (N : B →ₗ[K] B) := (B × B) ⧸ (coupled N).range
abbrev project (N : B →ₗ[K] B) : (B × B) →ₗ[K] Boundary N := (coupled N).range.mkQ

theorem project_eq_iff {N : B →ₗ[K] B} (sq : ∀ x, N (N x) = 0) (u v : B × B) :
    project N u = project N v ↔ u.1 - N u.2 = v.1 - N v.2 := by
  rw [project,Submodule.mkQ_apply,Submodule.mkQ_apply,Submodule.Quotient.eq]
  have h : u.1 - N u.2 = v.1 - N v.2 ↔ (u-v).1 = N (u-v).2 := by
    simp only [Prod.fst_sub,Prod.snd_sub,map_sub]
    exact sub_eq_sub_iff_sub_eq_sub
  rw [h]
  constructor
  · rintro ⟨w,e⟩
    rw [← e,coupled_apply]
    simp [sq]
  · intro e
    refine ⟨((u-v).2,0),?_⟩
    rw [coupled_apply]
    exact Prod.ext e.symm (by simp)

theorem project_kills (N : B →ₗ[K] B) (v : B × B) :
    project N (coupled N v) = 0 := by
  rw [project,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  exact ⟨v,rfl⟩

/-- An intertwiner acts on both tensor coordinates, hence on the boundary. -/
def boundaryMap {N : B →ₗ[K] B} {P : C →ₗ[K] C} (f : B →ₗ[K] C)
    (comm : ∀ x, f (N x) = P (f x)) : Boundary N →ₗ[K] Boundary P :=
  (coupled N).range.liftQ ((project P).comp (f.prodMap f)) (by
    rintro _ ⟨v,rfl⟩
    rw [mem_ker,LinearMap.comp_apply,LinearMap.prodMap_apply,coupled_apply]
    simpa only [map_add,comm,coupled_apply] using project_kills P (f v.1,f v.2))

theorem boundaryMap_injective {N : B →ₗ[K] B} {P : C →ₗ[K] C} (f : B →ₗ[K] C)
    (comm : ∀ x, f (N x) = P (f x)) (hf : Injective f) (sq : ∀ x, P (P x) = 0) :
    Injective (boundaryMap f comm) := by
  have sqN (x) : N (N x) = 0 := hf (by rw [comm,comm,sq,map_zero])
  intro u v
  obtain ⟨u,rfl⟩ := (coupled N).range.mkQ_surjective u
  obtain ⟨v,rfl⟩ := (coupled N).range.mkQ_surjective v
  change project P (f u.1,f u.2) = project P (f v.1,f v.2) → project N u = project N v
  rw [project_eq_iff sq,project_eq_iff sqN]
  simp only [← comm,← map_sub,hf.eq_iff,imp_self]

/-- Tensor an invariant quotient with the top projection of the
rank-two degeneration, then descend to the coupled cokernel. -/
def topMap {N : B →ₗ[K] B} (f : B →ₗ[K] C)
    (kill : ∀ x, f (N x) = 0) : Boundary N →ₗ[K] C :=
  (coupled N).range.liftQ (f.comp (fst K B B)) (by
    rintro _ ⟨v,rfl⟩
    exact kill v.1)

theorem topMap_surjective {N : B →ₗ[K] B} (f : B →ₗ[K] C)
    (kill : ∀ x, f (N x) = 0) (hf : Surjective f) : Surjective (topMap f kill) := by
  intro y
  obtain ⟨x,rfl⟩ := hf y
  exact ⟨project N (x,0),rfl⟩

/-- The edge class in the kernel of the first logarithm gives a
well-defined nonzero unit in the coupled cokernel. -/
theorem edge_unit {N : B →ₗ[K] B} (sq : ∀ x, N (N x) = 0)
    {x : B} (h : x ≠ 0) (fix : N x = 0) :
    project N (x,0) ≠ 0 ∧ ∀ a : K, project N (x,a • x) = project N (x,0) := by
  constructor
  · rw [← (project N).map_zero,ne_eq,project_eq_iff sq]
    simpa using h
  · intro a
    rw [project_eq_iff sq]
    simp [fix]

end JSP1045.Prym
#print axioms JSP1045.Prym.boundaryMap_injective
#print axioms JSP1045.Prym.topMap_surjective
#print axioms JSP1045.Prym.edge_unit
