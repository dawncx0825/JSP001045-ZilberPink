import JSP1045.PrymDivSubbasis
import OAI.NumberTheory.Transcendence.Lefschetz.TransportAlong

/-! The action of the marked arithmetic system on the anti-invariant
Betti eigenspace, and its invariance under arbitrary Cartesian pullback. -/
noncomputable section
set_option maxHeartbeats 115000
namespace JSP1045.Prym
open AlgebraicGeometry CategoryTheory SFT
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open OAI.AlgebraicGeometry.ZilberPink Coefficients FlagGeneration.CurveDetection
open Betti Matrix Module Cell Analytic

variable {n k : Type} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    {H K : Hall} {X : SchFT H.A} {j : X ⟶ X}

def MinusAction (H : Hall) (X : SchFT H.A) (j : X ⟶ X) (V : ArithmeticSystem 2 H k) : Prop :=
  ∀ (h : (single X).Stiff (SFT.anOver _) H.seat) (x : H.Mark),
    ∃ d : (k → ℚ) ≃ₗ[ℚ] LinearMap.ker (pullB (H.seat (H.loc x)) ℚ 1 (singleMap j) + 1),
      ∀ (q : Path (H.loc x) (H.loc x)) y,
        h.tr ℚ 1 (.mk q) (d y).val = (d ((V.betti x x (.mk q)).val *ᵥ y)).val

theorem minus_action {m : Marking H n (single X) 1}
    {b : Basis n H.A ((single X).HN 1)}
    {R : Panel 2 H n} (frame : m.DefinesPeriodFrame b R)
    (τ : R.Map R) (ht : ∀ r, Expresses τ.β
      (pullB (H.seat (H.loc r)) ℚ 1 (singleMap j) ∘ m.b r) (m.b r))
    {Q : Panel 2 H k} (f : Q.Map R) (mono : f.Mono)
    (hf : LinearMap.range (Matrix.toLin' f.β) = LinearMap.ker (Matrix.toLin' (τ.β + 1))) :
    MinusAction H X j Q.toArithmeticSystem := by
  intro h x
  obtain ⟨d,_,rep⟩ := subbasis (H := H) (X := single X) (i := 1) (m := m) (R := R) (Q := Q)
    h frame.toDefinesRail.toDefinesArithmeticTransport x
      (pullB (H.seat (H.loc x)) ℚ 1 (singleMap j)) (ht x) f mono hf
  exact ⟨d,rep⟩

private def move {A B : Type} [AddCommGroup A] [AddCommGroup B] [Module ℚ A] [Module ℚ B]
    (e : A ≃ₗ[ℚ] B) (t : Module.End ℚ A) (u : Module.End ℚ B)
    (h : ∀ x, u (e x) = e (t x)) :
    LinearMap.ker (t + 1) ≃ₗ[ℚ] LinearMap.ker (u + 1) :=
  e.submoduleMap _ |>.trans (LinearEquiv.ofEq _ _ (by
    ext y
    obtain ⟨a,rfl⟩ := e.surjective y
    refine Iff.trans (b := a ∈ LinearMap.ker (t + 1)) ?_ ?_
    · constructor
      · rintro ⟨w,hw,eq⟩
        exact (e.injective eq) ▸ hw
      · exact fun ha => ⟨a,ha,rfl⟩
    simp only [LinearMap.mem_ker,LinearMap.add_apply,Module.End.one_apply,h,← map_add,
      map_eq_zero_iff e e.injective]))

theorem MinusAction.pull {V : ArithmeticSystem 2 H k}
    (hv : MinusAction H X j V) (h : (single X).Stiff (SFT.anOver _) H.seat)
    {Y : SchFT K.A} {l : Y ⟶ Y} {f : Pass K H} (a : Cart (Sp.map f.ψ) Y X)
    (ha : a.Comm a l j) : MinusAction K Y l (V.pull f) := by
  intro g x
  obtain ⟨d,rep⟩ := hv h (f.lift x)
  let e := f.seatOfEq (f.loc_lift x).symm
  let p := (Along.isCart_singleCart a).pullBEquiv ℚ 1 e
  let t := pullB (H.seat (H.loc (f.lift x))) ℚ 1 (singleMap j)
  let u := pullB (K.seat (K.loc x)) ℚ 1 (singleMap l)
  let b := move p t u ((Along.comm_singleCart ha).pullB ℚ 1 e)
  refine ⟨d.trans b,fun q y => ?_⟩
  let r := (q.map f.pt.continuous).cast (f.loc_lift x) (f.loc_lift x)
  have hr : (V.pull f).betti x x (.mk q) = V.betti (f.lift x) (f.lift x) (.mk r) := by
    apply V.pull_betti
    unfold r
    rw [Path.Homotopic.Quotient.mk_cast,Path.Homotopic.Quotient.mk_map]
    exact (Path.Homotopic.Quotient.cast_heq ..).symm
  rw [hr]
  exact ((Along.singleCart a).pullB_trPath ℚ 1 g h q r (fun z => f.seat _) e e (d y).val).symm.trans
    (congrArg p (rep r y))

namespace MarkedSmoothing
variable {L : Hall} {U : SNC L.A} {I : Type}
    {z : I → (base (Sp L.A) ⟶ U.U)} {N : ℕ} (Z : MarkedSmoothing U z N)

theorem minus_rich [Connectivity] [StiffGeometry] (hd : ∀ x, U.U.π.rdim x = 1)
    (pc : PathConnectedSpace (U.U.pt (L.seat (L.loc L.zero))))
    (V : Coeff Z.C.star.U.H k)
    (h : MinusAction Z.C.star.U.H Z.cov.curve Z.cov.flip V.toArithmeticSystem) :
    Rich (Z.coupled V).toArithmeticSystem := by
  obtain ⟨d,rep⟩ := h Z.cov.stiff Z.C.star.U.H.zero
  exact Z.coupled_rich hd pc V Z.C.star.U.H.zero d rep

end MarkedSmoothing
end JSP1045.Prym
#print axioms JSP1045.Prym.minus_action
#print axioms JSP1045.Prym.MinusAction.pull
#print axioms JSP1045.Prym.MarkedSmoothing.minus_rich
