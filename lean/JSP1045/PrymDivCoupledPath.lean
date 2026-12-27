import JSP1045.PrymQuotient

/-! Arithmetic transport on the full tensor cokernel. In ordered clock
coordinates the twisted clock matrix has rows (1,0) and (a,c), with c
the cyclotomic character. The mixed term is retained in the quotient. -/
noncomputable section
namespace JSP1045.Prym.Boundary
open LinearMap Function

variable {K B C M : Type} [Field K] [AddCommGroup B] [Module K B]
    [AddCommGroup C] [Module K C] [AddCommGroup M] [Module K M]
    {N : B →ₗ[K] B} {P : C →ₗ[K] C}

def liftPair (A : B →ₗ[K] C) (a c : K) : B × B →ₗ[K] C × C :=
  (A.comp (fst K B B)).prod (a • A.comp (fst K B B) + c • A.comp (snd K B B))

lemma liftPair_apply (A : B →ₗ[K] C) (a c : K) (v : B × B) :
    liftPair A a c v = (A v.1,a • A v.1 + c • A v.2) := rfl

variable (A : B →ₗ[K] C) (a c : K) (scale : ∀ x, A (N x) = c • P (A x))

include scale in
lemma logarithm (v : B × B) :
    liftPair A a c (coupled N v) = coupled P (c • liftPair A a c v) := by
  rw [liftPair_apply,coupled_apply,coupled_apply,liftPair_apply]
  simp only [Prod.smul_fst,Prod.smul_snd,map_smul,map_add,scale,smul_add]
  rw [smul_comm a c,add_left_comm]

def action (scale : ∀ x, A (N x) = c • P (A x)) : Boundary N →ₗ[K] Boundary P :=
  (coupled N).range.liftQ ((project P).comp (liftPair A a c)) (by
    rintro _ ⟨v,rfl⟩
    rw [mem_ker,LinearMap.comp_apply,logarithm A a c scale,project_kills])

lemma action_project (v : B × B) :
    action A a c scale (project N v) = project P (A v.1,a • A v.1 + c • A v.2) := rfl

lemma action_coord (sq : ∀ x, P (P x) = 0) (v : B × B) :
    action A a c scale (project N v) =
      project P (A (v.1 - N v.2) - a • P (A (v.1 - N v.2)),0) := by
  rw [action_project,project_eq_iff sq]
  simp only [map_sub,scale,map_add,map_smul,sq,smul_zero,sub_zero,map_zero]
  abel

lemma action_unit (sq : ∀ x, P (P x) = 0) {u : B} (fix : P (A u) = 0) :
    action A a c scale (project N (u,0)) = project P (A u,0) := by
  rw [action_coord A a c scale sq]
  simp [fix]

theorem action_top {L : Type} [AddCommGroup L] [Module K L]
    (f : B →ₗ[K] M) (g : C →ₗ[K] L) (R : M →ₗ[K] L)
    (hf : ∀ x, f (N x) = 0) (hg : ∀ y, g (P y) = 0) (compat : ∀ x, g (A x) = R (f x))
    (u : Boundary N) :
    topMap g hg (action A a c scale u) = R (topMap f hf u) := by
  obtain ⟨v,rfl⟩ := (coupled N).range.mkQ_surjective u
  exact compat v.1

end JSP1045.Prym.Boundary
#print axioms JSP1045.Prym.Boundary.logarithm
#print axioms JSP1045.Prym.Boundary.action_coord
#print axioms JSP1045.Prym.Boundary.action_top
