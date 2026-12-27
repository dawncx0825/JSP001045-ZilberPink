import OAI.NumberTheory.Transcendence.Geo.QC.SpreadBasis

/-! The anti-invariant module commutes with arbitrary base change by
right exactness of the cokernel description. -/
noncomputable section
namespace JSP1045.Prym.Pure
open OAI.NumberTheory.Transcendence Function Module
open scoped TensorProduct

variable {R S V W : Type} [CommRing R] [CommRing S]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module S W]

abbrev minus (f : V →ₗ[R] V) := LinearMap.ker (f + LinearMap.id)

def diff {f : V →ₗ[R] V} (h : Involutive f) : V →ₗ[R] minus f :=
  (LinearMap.id - f).codRestrict _ (fun x => by
    change f (x - f x) + (x - f x) = 0
    rw [map_sub,h x]; abel)

lemma diff_right [Algebra ℚ R] {f : V →ₗ[R] V} (h : Involutive f) :
    Function.Exact (f + (LinearMap.id : V →ₗ[R] V)) (diff (f := f) h) ∧ Surjective (diff (f := f) h) := by
  have half (x : V) : (algebraMap ℚ R (1/2)) • (x+x) = x := by
    rw [← two_smul R,smul_smul]
    have e : (algebraMap ℚ R (1/2))*2 = 1 := by
      have hq : algebraMap ℚ R 2 = 2 := by rw [← one_add_one_eq_two, map_add, map_one, one_add_one_eq_two]
      rw [← hq,← map_mul]; norm_num
    rw [e,one_smul]
  constructor
  · intro y
    constructor
    · intro e
      have a : y - f y = 0 := congrArg Subtype.val e
      refine ⟨(algebraMap ℚ R (1/2)) • y,?_⟩
      rw [map_smul,LinearMap.add_apply,LinearMap.id_apply,← sub_eq_zero.mp a,half]
    · rintro ⟨x,rfl⟩
      apply Subtype.ext
      change (f x + x) - f (f x + x) = 0
      rw [map_add,h x,add_comm,sub_self]
  · rintro ⟨x,hx⟩
    have e : f x + x = 0 := hx
    refine ⟨(algebraMap ℚ R (1/2)) • x,Subtype.ext ?_⟩
    change (algebraMap ℚ R (1/2)) • x - f ((algebraMap ℚ R (1/2)) • x) = x
    rw [map_smul,← smul_sub,eq_neg_of_add_eq_zero_left e,sub_neg_eq_add,half]

lemma change_minus [Algebra ℚ R] [Algebra ℚ S]
    {f : V →ₗ[R] V} {g : W →ₗ[S] W} (h : Involutive f) (k : Involutive g)
    {σ : R →+* S} (u : V →ₛₗ[σ] W) (bc : IsBC σ u) (co : ∀ x, g (u x) = u (f x)) :
    ∃ v : minus f →ₛₗ[σ] minus g, IsBC σ v := by
  let v := (u.comp (minus f).subtype).codRestrict (minus g) (fun x => by
    change g (u x.val) + u x.val = 0
    rw [co,← map_add,show f x.val + x.val = 0 from x.prop,map_zero])
  refine ⟨v,IsBC.of_right_exact (f + LinearMap.id) (diff h) (g + LinearMap.id) (diff k)
    u u v ?_ ?_ (diff_right h).1 (diff_right h).2 (diff_right k).1 (diff_right k).2 bc bc⟩
  · intro x
    change g (u x) + u x = u (f x + x)
    rw [co,map_add]
  · intro x
    apply Subtype.ext
    change u x - g (u x) = u (x - f x)
    rw [co,map_sub]

lemma spread [IsDomain R] [IsNoetherianRing R] [Module.Finite R V] :
    ∃ r : R, r ≠ 0 ∧ ∀ {S : Type} [CommRing S] (σ : R →+* S), IsUnit (σ r) →
      ∀ {W : Type} [AddCommGroup W] [Module S W] (u : V → W), IsBC σ u → Module.Free S W := by
  have := Module.finitePresentation_of_finite R V
  let K := FractionRing R
  have loc : Localizes (algebraMap R K) (nonZeroDivisors R) := by
    unfold Localizes
    rw [toAlgebra_algebraMap]
    exact inferInstanceAs (IsFractionRing R K)
  obtain ⟨r,hr,a⟩ := (IsBC.tensor R K V).spread_free loc
  exact ⟨r,nonZeroDivisors.ne_zero hr,a⟩

lemma spread_minus [IsDomain R] [IsNoetherianRing R] [Module.Finite R V] [Algebra ℚ R]
    {f : V →ₗ[R] V} (h : Involutive f) :
    ∃ r : R, r ≠ 0 ∧ ∀ {S : Type} [CommRing S] [Algebra ℚ S] (σ : R →+* S), IsUnit (σ r) →
      ∀ {W : Type} [AddCommGroup W] [Module S W] (u : V →ₛₗ[σ] W), IsBC σ u →
      ∀ (g : W →ₗ[S] W), Involutive g → (∀ x, g (u x) = u (f x)) →
        Module.Free S W ∧ Module.Free S (minus g) := by
  obtain ⟨r,hr,a⟩ := spread (R := R) (V := V)
  obtain ⟨s,hs,b⟩ := spread (R := R) (V := minus f)
  refine ⟨r*s,mul_ne_zero hr hs,?_⟩
  intro S _ _ σ unit W _ _ u bc g hg co
  rw [map_mul,(Commute.all _ _).isUnit_mul_iff] at unit
  obtain ⟨v,hv⟩ := change_minus h hg u bc co
  exact ⟨a σ unit.1 u bc,b σ unit.2 v hv⟩

end JSP1045.Prym.Pure
#print axioms JSP1045.Prym.Pure.spread_minus
