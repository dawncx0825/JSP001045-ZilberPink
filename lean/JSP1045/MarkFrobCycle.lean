import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.EtaleClass
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! Semilinear transport of the Kummer-normalized supported classes
of prime divisors. A geometric Frobenius fixing the prime acts by q. -/
noncomputable section
set_option maxHeartbeats 20000
namespace JSP1045.FrobWeight
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence PeriodRelations CycleClass EtaleSupport

variable {k : Type} [Field k] [IsAlgClosed k] {r n q : ℕ}
    {X Y : SchFT k} [Smooth X.π] [Smooth Y.π] {x : X.X} {y : Y.X}

omit [IsAlgClosed k] in
lemma sp_iso (σ : k ≃+* k) : IsIso (Sp.map σ.toRingHom) :=
  ⟨Sp.map σ.symm.toRingHom,
    by rw [← Sp.map_comp, ← Sp.map_id]; exact congrArg Sp.map (RingHom.ext σ.apply_symm_apply),
    by rw [← Sp.map_comp, ← Sp.map_id]; exact congrArg Sp.map (RingHom.ext σ.symm_apply_apply)⟩

lemma transport_prime [LocalEtaleClass] (z : KummerRoot n k)
    (hx : Order.coheight x = r) (hy : Order.coheight y = r)
    (σ : k ≃+* k) (f : Y.X ⟶ X.X) [IsOpenImmersion f]
    (e : f ≫ X.π = Y.π ≫ Sp.map σ.toRingHom) (s : f ⁻¹' closure {x} = closure {y}) :
    pull f s.le (etale.supported z X r x) = etale.supported (z.map σ.toRingHom) Y r y := by
  rw [← etale.normalized_iff _ _ _ _ hy]
  intro U j _ I _ h a ha hl
  have := sp_iso σ
  have : Smooth (I.subschemeι ≫ (j ≫ f) ≫ X.π) := by
    rw [Category.assoc,e,← Category.assoc j,← Category.assoc]
    infer_instance
  have eq : (I.support : Set U) = (j ≫ f) ⁻¹' closure {x} := by
    change _ = j ⁻¹' (f ⁻¹' closure {x})
    rw [s,h]
  rw [pull_pull,etale.normalized z X r x hx _ _ eq a ha hl, Category.assoc,e,
    ← Category.assoc j,KummerRoot.pull_comp,KummerRoot.pull_sp]

lemma transport_open [LocalEtaleClass] (z : KummerRoot n k)
    (hx : Order.coheight x = r) (hy : Order.coheight y = r)
    (f : Y.X ⟶ X.X) [IsOpenImmersion f]
    (e : f ≫ X.π = Y.π) (s : f ⁻¹' closure {x} = closure {y}) :
    pull f s.le (etale.supported z X r x) = etale.supported z Y r y := by
  have eq : f ≫ X.π = Y.π ≫ Sp.map (RingEquiv.refl k).toRingHom := by
    change _ = Y.π ≫ Sp.map (RingHom.id k)
    rw [Sp.map_id,Category.comp_id,e]
  rw [transport_prime z hx hy _ f eq s]
  rfl

lemma transport_dyadic [LocalEtaleClass] {Z : SchFT ℂ} [Smooth Z.π] {x : Z.X}
    (z : KummerRoot (2^n) ℂ) (hx : Order.coheight x = 1)
    (σ : ℂ ≃+* ℂ) (f : Z.X ⟶ Z.X) [IsOpenImmersion f]
    (e : f ≫ Z.π = Z.π ≫ Sp.map σ.toRingHom) (s : f ⁻¹' closure {x} = closure {x})
    (χ : (cyclotomicCharacter ℂ 2 σ).val * q = 1) :
    pull f s.le (etale.supported z Z 1 x) = (q : ZMod (2^n)) • etale.supported z Z 1 x := by
  let u := Units.map (PadicInt.toZModPow n).toMonoidHom (cyclotomicCharacter ℂ 2 σ)
  have hu : (↑u⁻¹ : ZMod (2^n)) = q := by
    have h := congrArg (PadicInt.toZModPow n) χ
    rw [map_mul,map_natCast,map_one] at h
    exact (Units.inv_eq_of_mul_eq_one_right h)
  have hz : z.map σ.toRingHom = z.twist u := by
    apply KummerRoot.ext
    exact cyclotomicCharacter.spec _ _ _ z.pow_eq_one
  rw [transport_prime z hx hx _ f e s,hz,etale.supported_twist _ _ _ _ hx,hu,pow_one]

end JSP1045.FrobWeight
#print axioms JSP1045.FrobWeight.transport_dyadic
