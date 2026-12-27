import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.ArithmeticSystem

/-! Scalar centralizer for the relative first cohomology of a curve
with a moving node set. The only data used here are the graph
subspace, triviality on the quotient, and detection by pure motions.
There is no surjectivity hypothesis on the family of shears. -/
noncomputable section
namespace JSP1045.Prym

variable {F G V : Type} [Field F] [AddCommGroup V] [Module F V]

def Scalars (F : Type) [Field F] {V G : Type} [AddCommGroup V] [Module F V]
    (A : G → V ≃ₗ[F] V) : Prop :=
  ∀ T : V →ₗ[F] V, (∀ g v, T (A g v) = A g (T v)) → ∃ c : F, ∀ v, T v = c • v

structure Motions (A : G → V ≃ₗ[F] V) (E : Submodule F V) (P : Set G) : Prop where
  quotient (g : G) (v : V) : A g v - v ∈ E
  stationary (v : V) : v ∈ E ↔ ∀ g ∈ P, A g v = v

theorem Motions.scalars {A : G → V ≃ₗ[F] V} {E : Submodule F V} {P : Set G}
    (m : Motions A E P) (R : G → E ≃ₗ[F] E) (act : ∀ g (v : E), (R g v).val = A g v.val)
    (small : Scalars F R) (none : ∀ v : E, (∀ g, R g v = v) → v = 0) :
    Scalars F A := by
  intro T commute
  have keep (v : E) : T v.val ∈ E := by
    refine (m.stationary _).mpr fun g hg => ?_
    rw [← commute,(m.stationary _).mp v.property g hg]
  let S := (T.comp E.subtype).codRestrict E keep
  obtain ⟨c,h⟩ := small S fun g v => by
    apply Subtype.ext
    change T (R g v).val = (R g (S v)).val
    rw [act,commute,act]
    rfl
  have base (v : V) (hv : v ∈ E) : T v = c • v :=
    congrArg Subtype.val (h ⟨v,hv⟩)
  have equiv (g : G) (v : V) : A g (T v - c • v) = T v - c • v := by
    have e := base _ (m.quotient g v)
    rw [map_sub,commute,smul_sub] at e
    rw [map_sub,map_smul]
    rw [sub_eq_iff_eq_add.mp e]
    abel
  refine ⟨c, fun v => sub_eq_zero.mp ?_⟩
  let w : E := ⟨_, (m.stationary _).mpr (fun g _ => equiv g v)⟩
  have z := none w fun g => Subtype.ext ((act g w).trans (equiv g v))
  exact congrArg Subtype.val z

end JSP1045.Prym
#print axioms JSP1045.Prym.Motions.scalars
