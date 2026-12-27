import JSP1045.PrymActualNodal
import OAI.NumberTheory.Transcendence.Geo.Along.Betti

/-! The fibers of the proper topological probe are the actual complex
fibers of the double cover. The identification respects the involution. -/
noncomputable section
set_option maxHeartbeats 200000
namespace JSP1045.Prym.WholeCover
open AlgebraicGeometry CategoryTheory Scheme
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi

variable {K J : Hall} {X : Scheme.{0}} {π : X ⟶ Sp K.A}
    {L : X.Line} {s h : X.Raw} {W : BranchSystem L s h π} {u : Pass J K}
    {C : FreeBase (hallChart J) W.ι} (F : WholeCover W u C)
    {b : (Sp (MvPolynomial C.ι J.E)).pt ℂ}

open Analytic Betti Filter Topology
open Near Set

variable {y : C.forget.An b} (a : SectionAt (W := W) y)

lemma exchange_proj (x : F.disk a) : F.proj a (F.exchange a x) = F.proj a x := rfl
abbrev flipAt (t : ℂ) :=
  onLevel (U := {t}) (F.exchange a) (F.exchange_proj a)

def axisFiber (t : ℂ) : F.curve.pt (a.j t).val ≃ₜ fiber (F.proj a) t where
  toFun z := ⟨⟨(⟨z.val,by
    change (F.curve.π ≫ C.forget).pt z.val = b
    rw [pt.pt_comp,z.prop,(a.j t).prop]⟩,t),Subtype.ext z.prop⟩,rfl⟩
  invFun z := ⟨z.val.val.1.val,congrArg Subtype.val (z.val.prop.trans
    (congrArg a.j (show z.val.val.2 = t from z.prop)))⟩
  left_inv _ := rfl
  right_inv z := Subtype.ext (Subtype.ext (Prod.ext (Subtype.ext rfl)
    (show z.val.val.2 = t from z.prop).symm))
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

lemma fiber_flip (t : ℂ) (x : F.curve.pt (a.j t).val) :
    F.axisFiber a t (F.flip.an _ x) = F.flipAt a t (F.axisFiber a t x) := rfl

theorem square_zero [Smooth π] (hd : ∀ x, π.rdim x = 1) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ T : H (F.proj a) ε →ₗ[ℚ] H (F.proj a) ε, Transport (F.proj a) ε T →
      (T - LinearMap.id).comp (T - LinearMap.id) = 0 :=
  (F.nodal a hd).square

theorem specializes [Smooth π] (hd : ∀ x, π.rdim x = 1) :
    ∃ U ∈ 𝓝 (0 : ℂ), ∀ D ⊆ U, ∀ hd : D ∈ 𝓝 (0 : ℂ), IsClosed D →
      ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ m, Specializes (F.proj a) D ε m ∧
        ∀ x, m (pullH ℚ (F.flipAt a 0) 1 x) = pullH ℚ (F.flipAt a ε) 1 (m x) := by
  obtain ⟨U,hu,h⟩ := (F.nodal a hd).admits
  refine ⟨U,hu,fun D sub hd cl => ?_⟩
  filter_upwards [h D sub hd cl] with ε he
  obtain ⟨m,w⟩ := he
  exact ⟨m,w,w.natural w (F.exchange a) (F.exchange_proj a)⟩

end JSP1045.Prym.WholeCover
#print axioms JSP1045.Prym.WholeCover.specializes
#print axioms JSP1045.Prym.WholeCover.fiber_flip
