import JSP1045.PrymUnitAxis

/-! One edge over a Laurent extension receives all unit-adjusted
edge maps with a given face homomorphism. -/
noncomputable section
set_option maxHeartbeats 230000
namespace JSP1045.Prym.UnitAxis
open OAI.AlgebraicGeometry.ZilberPink Tangent
open Polynomial
variable {A B D W : Type} [CommRing A] [CommRing B] [CommRing D] [CommRing W]

abbrev U (t : A) := Localization.Away (time t)
abbrev loc (t : A) : R A →+* U t := algebraMap _ _

lemma domain [IsDomain A] {t : A} (n : t ≠ 0) : IsDomain (U t) := by
  have : IsDomain (R A) := IsLocalization.isDomain_localization
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero X_ne_zero))
  have nt : base A t ≠ 0 := by
    intro h
    have v := congrArg (plug (RingHom.id A) isUnit_one) h
    rw [read_base,map_zero,RingHom.id_apply] at v
    exact n v
  exact IsLocalization.isDomain_localization (Submonoid.powers_le.mpr
    (mem_nonZeroDivisors_of_ne_zero (mul_ne_zero nt (unit A).ne_zero)))

variable [Algebra ℚ A] [IsDomain A] {t : A} (ht : Clear t) (n : t ≠ 0)
    (g : A →+* D) (z : g t = 0)

def edge (ht : Clear t) (n : t ≠ 0) (g : A →+* D) (z : g t = 0) : Edge D (U t) where
  A := R A
  t := time t
  base := plug g isUnit_one
  loc := algebraMap _ _
  smooth := clear ht
  zero := by rw [time,map_mul,read_base,z,zero_mul]
  away := by rw [toAlgebra_algebraMap]; infer_instance
  conn := by
    have := domain n
    infer_instance

variable {e : Edge D W} (a : A →+* e.A) {d : e.A} (ud : IsUnit d)
    (b : e.base.comp a = g) (one : e.base d = 1) (co : e.t = a t * d)

omit [IsDomain A] [Algebra ℚ A] in
include ud co in
lemma sends : plug a ud (time t) = e.t := by
  rw [time,map_mul,read_base,read_v,co]

def square (ud : IsUnit d) (b : e.base.comp a = g) (one : e.base d = 1)
    (co : e.t = a t * d) : e.Square (edge ht n g z) :=
  e.square (F := edge ht n g z) (plug a ud) (RingHom.id _) 1
    ((sends a ud co).trans (pow_one _).symm) (by
      change (RingHom.id D).comp (plug g isUnit_one) = e.base.comp (plug a ud)
      apply ext
      · intro x
        change plug g isUnit_one (base A x) = e.base (plug a ud (base A x))
        rw [read_base,read_base]
        exact RingHom.congr_fun b.symm _
      change plug g isUnit_one (v A) = e.base (plug a ud (v A))
      rw [read_v,read_v,one])

end JSP1045.Prym.UnitAxis
#print axioms JSP1045.Prym.UnitAxis.square
