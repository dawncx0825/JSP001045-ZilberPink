import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Flat.Basic

namespace JSP1045.BettiFrame

lemma flat_embedding {A F : Type} [CommRing A] [IsDomain A] [Field F]
    (v : A →+* F) (hv : Function.Injective v) : v.Flat := by
  let i : FractionRing A →+* F := IsFractionRing.lift hv
  have h : i.comp (algebraMap A (FractionRing A)) = v :=
    RingHom.ext (IsFractionRing.lift_algebraMap (K := FractionRing A) hv)
  have ht : (algebraMap A (FractionRing A)).Flat :=
    RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat (FractionRing A) (nonZeroDivisors A))
  have hi : i.Flat := by
    letI := i.toAlgebra
    exact inferInstanceAs (Module.Flat (FractionRing A) F)
  exact h ▸ ht.comp hi

end JSP1045.BettiFrame
