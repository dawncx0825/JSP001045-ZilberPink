import JSP1045.PrymDivSectionProbe
import JSP1045.PrymDivSpinLoop
import JSP1045.PrymDivNearTransport
import JSP1045.PrymDivMarkAction

/-! Compare the entire topological smoothing probe to the punctured
algebraic family over the loop, including its two endpoints. -/
noncomputable section
set_option maxHeartbeats 255000
namespace JSP1045.Prym.WholeCover
open AlgebraicGeometry CategoryTheory Scheme SFT
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients
open Analytic Betti Filter _root_.Topology MumfordTate.M Milnor
open scoped unitInterval

variable {K J : Hall} {X : SchFT K.A} {L : X.X.Line} {s h : X.X.Raw}
    {W : BranchSystem L s h X.π} {u : Pass J K}
    {C : FreeBase (hallChart J) W.ι}
    {b : (Sp (MvPolynomial C.ι J.E)).pt ℂ} {y : C.forget.An b}
    (F : WholeCover W u C) (a : SectionAt (W := W) y)
    {P : InteriorCover W u C} (A : Cart (Sp.map C.star.loc.ψ) P.curve F.curve)

def intoDisk (w : ℂ) (x : F.curve.pt (a.j w).val) : Near.fiber (F.proj a) w := by
  have hx : F.pencil.pt x.val = b := by
    change (F.curve.π ≫ C.forget).pt x.val = b
    rw [pt.pt_comp,x.prop,(a.j w).prop]
  exact ⟨⟨(⟨x.val,hx⟩,w),Subtype.ext x.prop⟩,rfl⟩

def fromDisk (w : ℂ) (z : Near.fiber (F.proj a) w) : F.curve.pt (a.j w).val := by
  have hz : z.val.val.2 = w := z.prop
  exact ⟨z.val.val.1.val,congrArg Subtype.val (z.val.prop.trans (congrArg a.j hz))⟩

def diskFiber (w : ℂ) : F.curve.pt (a.j w).val ≃ₜ Near.fiber (F.proj a) w := by
  refine ⟨⟨F.intoDisk a w,F.fromDisk a w,fun _ => rfl,?_⟩,?_,?_⟩
  · intro z
    exact Subtype.ext (Subtype.ext (Prod.ext rfl (Eq.symm (show z.val.val.2 = w from z.prop))))
  · unfold intoDisk
    exact (((continuous_subtype_val.subtype_mk _).prodMk
      continuous_const).subtype_mk _).subtype_mk _
  · unfold fromDisk
    exact (continuous_subtype_val.comp
      (continuous_subtype_val.comp continuous_subtype_val).fst).subtype_mk _

variable {x : C.star.U.Pt} (γ : Path x x) {ε : ℝ}

abbrev onPath :=
  {z : P.curve.X.pt ℂ × I // P.curve.π.pt z.1 = C.star.U.H.seat (γ z.2)}

def traceMap (hr : ∀ i, (Sp.map C.star.loc.ψ).pt (C.star.U.H.seat (γ i)) =
    (a.j (spin ε i)).val) : C(onPath (P := P) γ, Near.probe (F.proj a) ε) := by
  have he (z : onPath (P := P) γ) :
      F.curve.π.pt (A.hom.pt z.val.1) = (a.j (spin ε z.val.2)).val := by
    rw [← pt.pt_comp,A.pb.w,pt.pt_comp]
    exact (congrArg (Sp.map C.star.loc.ψ).pt z.prop).trans (hr _)
  have h (z : onPath (P := P) γ) : F.pencil.pt (A.hom.pt z.val.1) = b := by
    change (F.curve.π ≫ C.forget).pt _ = _
    rw [pt.pt_comp,he]
    exact (a.j _).prop
  refine ⟨fun z => ⟨(⟨(⟨A.hom.pt z.val.1,h z⟩,spin ε z.val.2),Subtype.ext (he z)⟩,z.val.2),rfl⟩,?_⟩
  have cs : Continuous (spin ε) := by unfold spin;fun_prop
  exact ((((A.hom.continuous_pt.comp continuous_subtype_val.fst).subtype_mk _).prodMk
    (cs.comp continuous_subtype_val.snd)).subtype_mk _ |>.prodMk
    continuous_subtype_val.snd).subtype_mk _

def diskBetti (hx : (Sp.map C.star.loc.ψ).pt (C.star.U.H.seat x) =
    (a.j ε).val) : Near.H (F.proj a) ε ≃ₗ[ℚ] P.betti x := by
  let f := (A.ptHomeo hx).trans (F.diskFiber a ε)
  exact (LinearEquiv.ofBijective _ (pullH_bijective ℚ ⟨f,f.continuous⟩
    f.isHomeomorph 1)).trans
      (Cell.singleS (SFT.anFunctor (C.star.U.H.seat x)) ℚ 1 P.curve).symm

end JSP1045.Prym.WholeCover
#print axioms JSP1045.Prym.WholeCover.traceMap
#print axioms JSP1045.Prym.WholeCover.diskBetti
