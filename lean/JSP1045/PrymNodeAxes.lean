import JSP1045.PrymNodeSurround
import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-! The affine plane over a Hall with its central marking.
Every normalized principal open has a pointed retraction to the
original base, as a strict equality of passes. -/
noncomputable section
set_option maxHeartbeats 235000
namespace JSP1045.Prym.NodeOrbit
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open scoped TensorProduct

variable (K : Hall)

abbrev origin : MvPolynomial Bool K.A →+* K.A := MvPolynomial.eval 0

lemma origin_surjective : Function.Surjective (origin K) :=
  fun x => ⟨MvPolynomial.C x,MvPolynomial.eval_C _⟩

abbrev planeHall : Hall where
  E := K.E
  A := MvPolynomial Bool K.A
  smooth := Algebra.Smooth.comp K.E K.A _
  geometric F _ _ := by
    let i := Algebra.TensorProduct.comm K.E (MvPolynomial Bool K.A) F
    let j : F ⊗[K.E] MvPolynomial Bool K.A ≃ₐ[F] MvPolynomial Bool (F ⊗[K.E] K.A) :=
      MvPolynomial.rTensorAlgEquiv
    have := K.geometric F
    have : IsDomain (F ⊗[K.E] K.A) :=
      (Algebra.TensorProduct.comm K.E F K.A).injective.isDomain _
    have := j.injective.isDomain _
    exact i.injective.isDomain _
  a := ⟨K.a.toRingHom.comp (origin K),fun r => by
    rw [RingHom.comp_apply,MvPolynomial.algebraMap_apply]
    rw [show origin K (MvPolynomial.C (algebraMap K.E K.A r)) = _ from MvPolynomial.eval_C _]
    exact K.a.commutes r⟩

def forgetAxes : Hom (planeHall K) K where
  ψ := MvPolynomial.C
  le := le_rfl
  comm _ := rfl

def zeroAxes : Hom K (planeHall K) where
  ψ := origin K
  le := le_rfl
  comm r := MvPolynomial.eval_C _

lemma forget_zero : (forgetAxes K).comp (zeroAxes K) = Hom.id K :=
  Hom.ext (RingHom.ext fun _ => MvPolynomial.eval_C _)

lemma forget_anchor : (forgetAxes K).Anchored :=
  Sol.ext fun x => congrArg K.a (show origin K (MvPolynomial.C x) = x from MvPolynomial.eval_C _)

lemma zero_anchor : (zeroAxes K).Anchored := rfl

structure Axes (K : Hall) (w : (planeHall K).A) where
  J : Hall
  loc : Pass J (planeHall K)
  open_eq : loc.Inlet w
  marked : loc.Pointed
  proj : Pass J K
  proj_pt : proj.Pointed
  proj_eq : proj.toHom = (forgetAxes K).comp loc.toHom
  zero : Pass K J
  zero_pt : zero.Pointed
  zero_eq : (loc.comp zero).toHom = zeroAxes K
  retract : proj.comp zero = Pass.id K

theorem axes (w : (planeHall K).A) (hw : origin K w = 1) : Nonempty (Axes K w) := by
  let := GeometricPeriods.Tin.of_prerequisites
  obtain ⟨J,l,h,p⟩ := Pass.inlet (H := planeHall K) w (by
    change K.a (origin K w) ≠ 0
    rw [hw,map_one]
    exact one_ne_zero)
  obtain ⟨a,ea,pa⟩ := (forget_anchor K).exists_pointed
  obtain ⟨o,eo,po⟩ := (zero_anchor K).exists_pointed
  obtain ⟨s,ps,ls⟩ := Pass.factor h p o po (by
    rw [eo]; change IsUnit (origin K w); rw [hw]; exact isUnit_one)
  refine ⟨⟨J,l,h,p,a.comp l,pa.comp p,by rw [Pass.comp_toHom,ea],s,ps,by rw [ls,eo],?_⟩⟩
  rw [Pass.comp_assoc,ls]
  refine Pass.eq ?_ K.zero (pa.comp po)
  rw [Pass.comp_toHom,ea,eo,forget_zero,Pass.id_toHom]

end JSP1045.Prym.NodeOrbit
#print axioms JSP1045.Prym.NodeOrbit.axes
