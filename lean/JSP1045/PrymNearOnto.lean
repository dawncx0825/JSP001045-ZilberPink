import JSP1045.PrymNearSheets
import JSP1045.PrymNearNoNodes
import JSP1045.PrymNearTwin
import OAI.NumberTheory.Transcendence.Geo.Betti.AnRegular

/-! Exact invariant cycles for the actual time slice of a branched
double cover over a smooth compact connected curve. -/
noncomputable section
set_option maxHeartbeats 420000
namespace JSP1045.Prym
open AlgebraicGeometry CategoryTheory Scheme Function Set Filter Topology
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems Analytic Betti
open OAI.AlgebraicGeometry.ZilberPink Jacobi
open Near Metric

theorem Near.Nodal.no_nodes_two {X : Type} [TopologicalSpace X] [T2Space X]
    {p : C(X,ℂ)} {N : Set X} (h : Nodal p N) (he : ¬N.Nonempty) :
    TwoComponents p := by
  intro V hv
  let M := interior {x | CanMove p ∅ x}
  have hm (z) (hz : p z = 0) : z ∈ M :=
    mem_interior_iff_mem_nhds.mpr
      ((h.move z hz (fun m => he ⟨z,m⟩)).eventually p.continuous.continuousAt)
  have v : (p '' Mᶜ)ᶜ ∈ 𝓝 (0:ℂ) :=
    (h.proper.isClosedMap _ isOpen_interior.isClosed_compl).isOpen_compl.mem_nhds
      (by rintro ⟨z,hz,e⟩;exact hz (hm z e))
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (inter_mem hv v)
  have move (x) (hx : p x ∈ ball 0 r) : CanMove p ∅ x :=
    (interior_subset : M ⊆ {z | CanMove p ∅ z})
      (Classical.byContradiction fun n => (sub hx).2 ⟨x,n,rfl⟩)
  refine ⟨_,ball_mem_nhds 0 hr,sub.trans inter_subset_left,⟨convex_ball ..,isOpen_ball⟩,?_⟩
  exact fun t ht x => (Tube.clean p h.proper move ht.1 (.convex (convex_ball ..) _)).2 _


private lemma axis_sft {J : Hall} {ι : Type} [Finite ι] (C : FreeBase (hallChart J) ι) :
    IsSFT C.forget := by
  let g := Sp.map (MvPolynomial.C : J.E →+* MvPolynomial C.ι J.E)
  have : IsSFT (C.forget ≫ g) := by
    unfold g FreeBase.forget FreeBase.axes
    rw [← Sp.map_comp,MvPolynomial.eval₂Hom_comp_C]
    exact (SFT.aff J.E C.Y.A).sft
  exact IsSFT.of_comp _ g

namespace WholeCover
variable {K J : Hall} {X : SchFT K.A} {L : X.X.Line} {s h : X.X.Raw}
    {W : BranchSystem L s h X.π} {u : Pass J K} {C : FreeBase (hallChart J) W.ι}
    (F : WholeCover W u C) {b : (Sp (MvPolynomial C.ι J.E)).pt ℂ}
    {y : C.forget.An b} (a : SectionAt (W := W) y)

lemma pencil_regular [AnRegular] (b : (Sp (MvPolynomial C.ι J.E)).pt ℂ) :
    BettiRegular (F.pencil.An b) := by
  have := axis_sft C
  have : IsSFT F.pencil := by unfold pencil;infer_instance
  exact AnRegular.regular ⟨_,F.pencil⟩ b

lemma disk_hol (z : F.disk a) (hz : F.proj a z = 0) :
    HolIsoAt (toSpace (F.toAxis b) a.j) z :=
  graph_hol _ a.j (F.clock b) (axisTime C) F.clock_eq
    (F.curve.π.continuous_an _) a.center a.left a.right z hz
    (Scheme.Hom.regAt_eval (F.curve.π.regAt_spCoord C.t _))

lemma disk_clock (z : F.disk a) (hz : F.proj a z = 0) :
    ∀ᶠ w in 𝓝 z, F.clock b (toSpace (F.toAxis b) a.j w) = F.proj a w := by
  have tt : Tendsto (F.proj a) (𝓝 z) (𝓝 0) := hz ▸ (F.proj a).continuous.tendsto z
  filter_upwards [tt.eventually a.right] with w hw
  change F.clock b w.val.1 = F.proj a w
  rw [F.clock_eq,w.prop]
  exact hw

variable [AnRegular] [Purity] [TracePurity] [IsProper X.π] [Smooth X.π]
    (hd : ∀ x, X.π.rdim x = 1) (hs : L.Reg s) (D : DoubleCover L (s^2))
    (hc : ConnectedSpace (X.pt (facePt (W := W) (u := u) (C := C) y.val)))

include hd hs D hc

lemma two_components (ne : (F.singular a).Nonempty) : TwoComponents (F.proj a) := by
  obtain ⟨ca,cb,all⟩ := F.closed_sheets a hs D hc
  refine two_of_sheets (F.proj a) (F.proj_proper a) (F.clock b) (F.pencil_regular b)
    (toSpace (F.toAxis b) a.j) (fun _ _ e h => Subtype.ext (Prod.ext e h))
    (F.disk_hol a) (F.disk_clock a) (F.firstSheet b) (F.secondSheet b)
    (F.upperSheet a) (F.lowerSheet a) ca.1 cb.1 ca.2 cb.2
    (fun _ => Iff.rfl) (fun _ => Iff.rfl) all ?_ ?_ (fun _ h => h.1) (fun _ h => h.1) ?_ ?_
  · rw [F.intersection];exact F.singular_finite a hd
  · rwa [F.intersection]
  · intro x hx m
    rw [F.intersection] at m
    exact F.sheet_smooth hd (F.clock_zero a hx)
      (Classical.byContradiction fun n => m ⟨hx,n⟩)
  · rw [F.intersection]
    exact fun x hx => F.sheet_axes hd (F.clock_zero a hx.1) hx.2

theorem two_of_curve : TwoComponents (F.proj a) := by
  have := (F.pencil_regular b).t2
  by_cases e : (F.singular a).Nonempty
  · exact F.two_components a hd hs D hc e
  exact (F.nodal a hd).no_nodes_two e

theorem onto {V : Set ℂ} (hv : V ∈ 𝓝 (0:ℂ)) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (i : H (F.proj a) 0 →ₗ[ℚ] H (F.proj a) ε),
      Specializes (F.proj a) V ε i → ∀ T, Near.Transport (F.proj a) ε T →
      LinearMap.range i = LinearMap.ker (T - LinearMap.id) := by
  have := (F.pencil_regular b).t2
  exact (F.nodal a hd).range_eq_ker (F.exchange_chart a hd) (F.two_of_curve a hd hs D hc) hv

end WholeCover
end JSP1045.Prym
#print axioms JSP1045.Prym.WholeCover.onto
