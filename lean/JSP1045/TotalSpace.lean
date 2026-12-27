import JSP1045.JointArcs
import JSP1045.MovingTests
import OAI.NumberTheory.Transcendence.MixedTate.Nori.MarkPt

/-! Regard the fibers of a spread as subsets of one fixed
semialgebraic space. -/
noncomputable section
namespace JSP1045.PanelGrowth

open Set _root_.Topology Filter Matrix AlgebraicGeometry CategoryTheory Module SFT
open scoped unitInterval
open OAI.NumberTheory.Transcendence Geo Cell Betti
open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
open OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies
open OAI.AlgebraicGeometry.ZilberPink Jacobi.GrowthData

variable (H : Hall) (X : SchFT H.A)

abbrev TotalSpace := (X.π ≫ (SFT.aff H.E H.A).π).An (Sp.pt (algebraMap H.E ℂ))

lemma total_space : SASpace univ (TotalSpace H X) := by
  have := X.sft
  have := (SFT.aff H.E H.A).sft
  infer_instance

lemma seat_sa : SA univ H.seat := by
  have : IsNoetherianRing H.A := Algebra.FiniteType.isNoetherianRing H.E _
  exact SA.sp_pt (air_iff.mp SA.self)

def totalFiber (t : H.Pt) : Set (TotalSpace H X) := {z | X.π.pt z.val = H.seat t}

lemma totalFiber_sa : SA univ (fun z : H.Pt × TotalSpace H X => z.2 ∈ totalFiber H X z.1) := by
  let Y := SFT.aff H.E H.A
  let p := Sp.pt (algebraMap H.E ℂ)
  let f (z : TotalSpace H X) : Y.pt p := ⟨X.π.pt z.val,
    (Scheme.pt.pt_comp X.π Y.π z.val).symm.trans z.prop⟩
  let g : H.Pt → Y.pt p := Sol.ptEquiv _ _
  have sf : SA univ f := SA.subtype_iff.mpr ((SA.pt X.π).comp SA.self.val)
  have sg : SA univ g := SA.subtype_iff.mpr (seat_sa H)
  have := Y.sft
  have : SAObject univ (Y.pt p) := SA.an_object Y.π SA.const_univ
  exact ((sf.comp SA.self.snd).eq (sg.comp SA.self.fst)).congr' fun _ => Subtype.ext_iff

def totalLift (t : H.Pt) (x : X.pt (H.seat t)) : TotalSpace H X :=
  ⟨x.val,(Scheme.pt.pt_comp X.π (SFT.aff H.E H.A).π x.val).trans
    ((congrArg _ x.prop).trans (Sol.ptEquiv (algebraMap H.E ℂ) H.A t).prop)⟩

def totalEquiv (t : H.Pt) : X.pt (H.seat t) ≃ₜ totalFiber H X t where
  toFun x := ⟨totalLift H X t x,x.prop⟩
  invFun x := ⟨x.val.val,x.prop⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by apply Continuous.subtype_mk; apply Continuous.subtype_mk; exact continuous_subtype_val
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

variable {H X} {B : Type} [Finite B]

lemma section_sa (y : base (Sp H.A) ⟶ X) :
    SA univ (fun t : H.Pt => (totalEquiv H X t (y.pt (basePt (H.seat t)))).val) :=
  SA.subtype_iff.mpr ((SA.pt y.hom).comp (seat_sa H))

lemma mark_cont (b : B) : Continuous (fun t : H.Pt => (markPt (H.seat t) B b).val) :=
  (markIn (Sp H.A) b).hom.continuous_pt.comp H.seat.continuous

end JSP1045.PanelGrowth
#print axioms JSP1045.PanelGrowth.totalFiber_sa
