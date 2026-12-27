import JSP1045.PrymTwoTransitive
import JSP1045.PrymPathShear

/-! A geometric centralizer test for a moving finite set of points.
The quotient representation here is the actual image of the connecting
map on singular cohomology. -/
noncomputable section
namespace JSP1045.Prym.PathShear
open OAI.NumberTheory.Transcendence Betti

variable {K U T : Type} [Field K] [TopologicalSpace U] [TopologicalSpace T]
    {u : C(T,U)} {A : relCohom K u 1 ≃ₗ[K] relCohom K u 1}

private def read [DiscreteTopology T] : cohom K T 0 ≃ₗ[K] (T → K) := by
  let l : cohom K T 0 →ₗ[K] (T → K) :=
    { toFun c x := value x c
      map_add' a b := funext fun x => map_add (value x) a b
      map_smul' r a := funext fun x => value_smul r a x }
  refine LinearEquiv.ofBijective l ⟨fun _ _ e => value_ext (fun x => congrFun e x),?_⟩
  intro f
  obtain ⟨a,e⟩ := exists_value f fun x y h => congrArg f
    ((isPreconnected_range h.some.continuous).subsingleton ⟨0,h.some.source⟩ ⟨1,h.some.target⟩)
  exact ⟨a,funext e⟩

def boundary (K : Type) [Field K] [DiscreteTopology T] (u : C(T,U)) :
    (T → K) →ₗ[K] LinearMap.ker (πH K u 1) :=
  ((δH K u (show (0:ℤ)+1 = 1 by decide)).comp read.symm.toLinearMap).codRestrict _
    fun x => πH_δH K u (show (0:ℤ)+1 = 1 by decide) _

theorem boundary_surjective [DiscreteTopology T] : Function.Surjective (boundary K u) := by
  intro v
  obtain ⟨a,h⟩ := (exact_δH_πH K u (show (0:ℤ)+1 = 1 by decide) v.val).mp v.property
  refine ⟨read a,Subtype.ext ?_⟩
  change δH K u (show (0:ℤ)+1 = 1 by decide) (read.symm (read a)) = v.val
  rwa [LinearEquiv.symm_apply_apply]

theorem boundary_value [DiscreteTopology T] {x y : T} (r : Path (u x) (u y)) (w : T → K) :
    relValue u r (boundary K u w).val = w y - w x := by
  change relValue u r (Cx.fiber.δ (pull K u) (by decide) (read.symm w)) = _
  rw [relValue_δ]
  exact congrArg₂ (· - ·) (congrFun (read.apply_symm_apply w) y)
    (congrFun (read.apply_symm_apply w) x)

theorem boundary_kernel [PathConnectedSpace U] [DiscreteTopology T] (w : T → K) :
    boundary K u w = 0 ↔ ∀ i j, w i = w j := by
  constructor
  · intro e i j
    have z := boundary_value (PathConnectedSpace.somePath (u j) (u i)) w
    rw [e,Submodule.coe_zero,map_zero] at z
    exact sub_eq_zero.mp z.symm
  · intro e
    refine Subtype.ext (relValue_ext u ?_ fun x y r => ?_)
    · exact ((boundary K u w).property : πH K u 1 _ = 0).trans (map_zero (πH K u 1)).symm
    · rw [boundary_value,e y x,sub_self,Submodule.coe_zero,map_zero]

variable (s : PathShear u A)

include s in
lemma diff (v : relCohom K u 1) : πH K u 1 (A v) = πH K u 1 v := by
  have z := LinearMap.mem_ker.mp (s.quotient v)
  rwa [map_sub,sub_eq_zero] at z

def action (s : PathShear u A) : LinearMap.ker (πH K u 1) ≃ₗ[K] LinearMap.ker (πH K u 1) where
  toFun x := ⟨A x,(s.diff x).trans x.property⟩
  invFun x := ⟨A.symm x,(s.diff _).symm.trans (by rw [A.apply_symm_apply];exact x.property)⟩
  left_inv x := Subtype.ext (A.symm_apply_apply _)
  right_inv x := Subtype.ext (A.apply_symm_apply _)
  map_add' x y := Subtype.ext (map_add A _ _)
  map_smul' r x := Subtype.ext (map_smul A _ _)

theorem equivariant [DiscreteTopology T] (σ : Equiv.Perm T)
    (moves : ∀ x, Joined (s.a x) (s.b (σ x))) (w : T → K) :
    boundary K u (w ∘ σ.symm) = s.action (boundary K u w) := by
  obtain ⟨z,h₀,h₁⟩ := s.carry (boundary K u w)
  have zero := s.ambient _ _ h₀
  rw [show πH K u 1 (boundary K u w).val = 0 from (boundary K u w).property,map_zero] at zero
  obtain ⟨a,rfl⟩ := (exact_δH_πH K s.v (show (0:ℤ)+1 = 1 by decide) z).mp zero
  rw [relPullH_δH] at h₀ h₁
  refine Subtype.ext (relValue_ext u ?_ fun x y r => ?_)
  · exact ((boundary K u (w ∘ σ.symm)).property : πH K u 1 _ = 0).trans
      (s.action (boundary K u w)).property.symm
  change _ = relValue u r (A _)
  rw [boundary_value,← h₁,δH_apply,relValue_δ,pullH_apply,value_pull,value_pull]
  have z' (i) : value (s.b i) a = value (s.a (σ.symm i)) a :=
    (value_joined a (by simpa only [Equiv.apply_symm_apply] using moves (σ.symm i))).symm
  rw [z',z']
  have h : Joined (u (σ.symm x)) (u (σ.symm y)) := by
    have pp (i) : Joined (u (σ.symm i)) (u i) := by
      have j := (moves (σ.symm i)).map (s.p.continuous.comp s.v.continuous)
      simpa only [Function.comp_apply,Equiv.apply_symm_apply,s.left,s.right,
        show ∀ t, s.p (s.i t) = t from DFunLike.congr_fun s.pi,
        show ∀ t, s.p (s.j t) = t from DFunLike.congr_fun s.pj] using j
    exact (pp x).trans ((show Joined (u x) (u y) from ⟨r⟩).trans (pp y).symm)
  have e := boundary_value h.some w
  rw [← h₀,δH_apply,relValue_δ,pullH_apply,value_pull,value_pull] at e
  exact e.symm

set_option maxHeartbeats 450000 in
theorem scalars [PathConnectedSpace U] [DiscreteTopology T] [Finite T] [CharZero K]
    {G : Type} {act : G → relCohom K u 1 ≃ₗ[K] relCohom K u 1}
    (C : ∀ g, PathShear u (act g)) (σ : G → Equiv.Perm T)
    (tracks : ∀ g x, Joined ((C g).a x) ((C g).b (σ g x)))
    (pair : ∀ i j a b, i ≠ j → a ≠ b → ∃ g, σ g i = a ∧ σ g j = b)
    (x y : T) (moves : ∀ γ : Path (u x) (u x), ∃ (g : G) (_ : σ g = 1)
      (q : Path ((C g).a x) ((C g).b x)) (r : Path ((C g).a y) ((C g).b y))
      (m : ℕ), 0 < m ∧ loopClass ((C g).track q) = m • loopClass γ ∧
      loopClass ((C g).track r) = 0) : Scalars K act := by
  let R := fun g => (C g).action
  have law : TwoTransitive σ R (boundary K u) :=
    ⟨pair,boundary_surjective,boundary_kernel,fun g => (C g).equivariant _ (tracks g)⟩
  have p (g) (h : σ g = 1) (x) : Joined ((C g).a x) ((C g).b x) := by
    simpa only [h,Equiv.Perm.one_apply] using tracks g x
  exact (motions C {g | σ g = 1} p x y moves).scalars R (fun _ _ => rfl)
    law.scalar law.fixed

end JSP1045.Prym.PathShear
#print axioms JSP1045.Prym.PathShear.scalars
