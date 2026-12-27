import JSP1045.SliceTower
import JSP1045.MarkFlat

/-! A common denominator for the marked curve on the generic fiber. -/
noncomputable section
namespace JSP1045.BettiFrame.Family.Generic
open AlgebraicGeometry CategoryTheory Filter
open OAI.NumberTheory.Transcendence Spread SFT
open scoped nonZeroDivisors

variable (R : Type) [CommRing R] [IsDomain R]
abbrev Stage := RingTower.Denom R⁰
abbrev ring := RingTower.localize R⁰ (FractionRing R)
abbrev tower := (ring R).spec
variable {R}

def gen (i : Stage R) : Localization.Away i.val →+* FractionRing R :=
  ((ring R).map (show (↑i : WithTop (Stage R)) ≤ ⊤ from le_top)).hom

set_option maxHeartbeats 500000
lemma gen_comp (i : Stage R) :
    (gen i).comp (algebraMap R _) = algebraMap R (FractionRing R) :=
  RingHom.ext (fun x => IsLocalization.Away.lift_eq (S := Localization.Away i.val) i.val (IsLocalization.map_units
    (FractionRing R) (⟨_, i.property⟩ : R⁰)) x)

def proj : ∀ i : WithTop (Stage R), (tower R).obj i ⟶ Sp R :=
  WithTop.recTopCoe (Sp.map (algebraMap R (FractionRing R)))
    (fun i => Sp.map (algebraMap R (Localization.Away i.val)))

lemma proj_comm {i j : WithTop (Stage R)} (h : i ≤ j) :
    (tower R).map h ≫ proj i = proj j := by
  induction i using WithTop.recTopCoe with
  | top =>
    induction j using WithTop.recTopCoe with
    | top => rw [Tower.map_refl, Category.id_comp]
    | coe j => exact (WithTop.not_top_le_coe j h).elim
  | coe i =>
    induction j using WithTop.recTopCoe with
    | top =>
      change Sp.map (gen i) ≫ Sp.map (algebraMap R _) = _
      rw [← Sp.map_comp, gen_comp]
      rfl
    | coe j =>
      have u : IsUnit (algebraMap R (Localization.Away j.val) i.val) :=
        isUnit_of_dvd_unit (map_dvd _ (show i.val ∣ j.val from WithTop.coe_le_coe.mp h))
          (IsLocalization.Away.algebraMap_isUnit _)
      let p := IsLocalization.Away.lift (S := Localization.Away i.val) i.val u
      change Sp.map p ≫ Sp.map (algebraMap R _) = _
      have eq : p.comp (algebraMap R _) = algebraMap R (Localization.Away j.val) :=
        RingHom.ext (fun x => IsLocalization.Away.lift_eq (S := Localization.Away i.val) i.val u x)
      rw [← Sp.map_comp, eq]
      rfl

end JSP1045.BettiFrame.Family.Generic
#print axioms JSP1045.BettiFrame.Family.Generic.proj_comm
