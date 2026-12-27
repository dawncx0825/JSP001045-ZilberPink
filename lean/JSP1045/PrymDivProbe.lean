import JSP1045.PrymDivSync
import OAI.NumberTheory.Transcendence.Lefschetz.StiffGeometry
import OAI.NumberTheory.Transcendence.Lefschetz.HSOps

/-! A synchronized loop compares the Betti transports on the interior
and universal double covers. The comparison uses the entire path probe. -/
noncomputable section
set_option maxHeartbeats 360000
namespace JSP1045.Prym.InteriorCover
open AlgebraicGeometry CategoryTheory Scheme Set Filter
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems MumfordTate.M Betti
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients
open scoped unitInterval

variable {K J : Hall} {X : SchFT K.A} {L : X.X.Line} {s h : X.X.Raw}
    {W : BranchSystem L s h X.π} {u : Pass J K} {C : FreeBase (hallChart J) W.ι}
    (P : InteriorCover W u C)

def curve : SchFT C.star.U.A := by
  have := P.proper
  have : IsSFT (P.D.p ≫ P.p) := {}
  exact ⟨P.D.Y,P.D.p ≫ P.p⟩

abbrev betti (x : C.star.U.Pt) := (Cell.single P.curve).HS
  (SFT.anFunctor (C.star.U.H.seat x)) ℚ 1

lemma stiff [StiffGeometry] : (Cell.single P.curve).Stiff (SFT.anOver _) C.star.U.H.seat :=
  Cell.stiff_of_smooth _ _ (fun _ => P.proper) (fun _ => P.smooth)

namespace Comparison

variable {P} {Y : SchFT ℂ} {«σ» : K.A →+* ℂ}
    {b : SFT.Cart (Sp.map «σ») Y X} {D : W.system}
    {B : Type} [TopologicalSpace B] [T2Space B] {e : (W.ι → ℂ) ≃ₜ B × ℂ}
    [Smooth X.π] [IsProper X.π] [IsLocallyNoetherian X.X]
    {x : C.star.U.Pt} (M : P.Comparison D)
    {a : (W.packet b D e).good}
    (ha : P.proj.pt (C.star.U.H.seat x) = W.atParam e («σ» := «σ») a.val)


def modelFiber (a : (W.packet b D e).good) : W.above D e («σ» := «σ») a.val ≃ₜ (W.packet b D e).Y a where
  toFun z := ⟨W.intoSpace D e z,(W.in_fiber D e a.val _).mpr z.prop⟩
  invFun y := ⟨y.val.val,(W.in_fiber D e a.val y.val).mp y.prop⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

def fiber (ha : P.proj.pt (C.star.U.H.seat x) = W.atParam e («σ» := «σ») a.val) : P.curve.pt (C.star.U.H.seat x) ≃ₜ (W.packet b D e).Y a :=
  (M.pb.anHomeomorph ha).trans (modelFiber a)

def identify (ha : P.proj.pt (C.star.U.H.seat x) = W.atParam e («σ» := «σ») a.val) : cohom ℚ ((W.packet b D e).Y a) 1 ≃ₗ[ℚ] P.betti x :=
  (LinearEquiv.ofBijective _ (pullH_bijective ℚ ⟨M.fiber (b := b) (a := a) ha,
    (M.fiber (b := b) (a := a) ha).continuous⟩
    (M.fiber (b := b) (a := a) ha).isHomeomorph 1)).trans
    (Cell.singleS (SFT.anFunctor (C.star.U.H.seat x)) ℚ 1 P.curve).symm

variable (q : Path x x) (r : Path a a)
    (hr : ∀ t, P.proj.pt (C.star.U.H.seat (q t)) = W.atParam e («σ» := «σ») (r t).val)

abbrev trace := {p : P.D.Y.pt ℂ × I // (P.D.p ≫ P.p).pt p.1 = C.star.U.H.seat (q p.2)}

def overPath (hr : ∀ t, P.proj.pt (C.star.U.H.seat (q t)) = W.atParam e («σ» := «σ») (r t).val) : C(trace (P := P) q, (W.packet b D e).probe r.toContinuousMap) := by
  let k (z : trace (P := P) q) := M.j.pt z.val.1
  have hk (z : trace (P := P) q) :
      (D.p ≫ W.paramMap).pt (k z) = W.atParam e («σ» := «σ») (r z.val.2).val := by
    dsimp only [k]
    rw [← pt.pt_comp,M.pb.w,pt.pt_comp,z.prop,hr]
  let z' (z : trace (P := P) q) : W.above D e («σ» := «σ») (r z.val.2).val := ⟨k z,hk z⟩
  refine ⟨fun z => ⟨(W.intoSpace D e (z' z), z.val.2),
    (W.in_fiber D e _ _).mpr (hk z)⟩,?_⟩
  exact (((M.j.continuous_pt.comp continuous_subtype_val.fst).subtype_mk _).prodMk
    continuous_subtype_val.snd).subtype_mk _

include ha hr in
lemma track [StiffGeometry] (y : cohom ℚ ((W.packet b D e).Y a) 1) :
    P.stiff.trPath ℚ 1 q (M.identify (a := a) ha y) =
      M.identify (a := a) ha (pullH ℚ ((W.packet b D e).route r) 1 y) := by
  obtain ⟨w,h0,h1⟩ := VanPacket.probe_ends (F := W.packet b D e) r y
  let f := C.star.U.H.seat.comp q.toContinuousMap
  let A := M.overPath q r hr
  let t := (Cell.singleS (SFT.anOver _ ⋙ SpaceOver.probe f) ℚ 1 P.curve).symm
    (pullH ℚ A 1 w)
  have ev (i : I) (ei : q i = x) (hi : r i = a) :
      (Cell.single P.curve).evS (SFT.anOver _) ℚ 1 f i (congrArg C.star.U.H.seat ei) t =
        M.identify (a := a) ha (VanPacket.value r.toContinuousMap i hi 1 w) := by
    apply (Cell.singleS (SFT.anFunctor (C.star.U.H.seat x)) ℚ 1 P.curve).injective
    rw [Cell.evS_def,Cell.singleS_natS]
    let l := Cell.singleS (SFT.anOver _ ⋙ SpaceOver.probe f) ℚ 1 P.curve
    let m := Cell.singleS (SFT.anFunctor (C.star.U.H.seat x)) ℚ 1 P.curve
    let g : C(P.curve.pt (C.star.U.H.seat x), (W.packet b D e).Y a) :=
      ⟨M.fiber (a := a) ha,(M.fiber (a := a) ha).continuous⟩
    let j := (SpaceOver.ev f i (congrArg C.star.U.H.seat ei)).app
      ((SFT.anOver _).obj P.curve)
    let k := (W.packet b D e).atFiber r.toContinuousMap i hi
    exact (congrArg (pullH ℚ j.hom 1) (l.apply_symm_apply (pullH ℚ A 1 w))).trans
      (((pullH_comp_apply ℚ A j.hom w).symm.trans (pullH_comp_apply ℚ k g w)).trans
        (m.apply_symm_apply (pullH ℚ g 1 (pullH ℚ k 1 w))).symm)
  have e0 := ev 0 q.source r.source
  have e1 := ev 1 q.target r.target
  rw [h0] at e0
  rw [h1] at e1
  rw [← e0,← e1]
  exact P.stiff.trPath_path _ _ _ _

end Comparison
end JSP1045.Prym.InteriorCover
#print axioms JSP1045.Prym.InteriorCover.Comparison.track
