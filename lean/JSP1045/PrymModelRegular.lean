import JSP1045.PrymActualPatch
import JSP1045.PrymTailChart
import JSP1045.PrymTailMark

/-! Regularity at all points in the domain of the lattice, including
approaches with varying transverse coordinates and arbitrary winding. -/
noncomputable section
set_option maxHeartbeats 320000
namespace JSP1045.Prym.Lattice.Chart.Model
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients HodgeMetric
open Filter _root_.Topology Set Disk Disk.Coordinates
open scoped unitInterval
variable {S : Hall} {n : Type} [DecidableEq n] [Fintype n]
    {b : CurveInduction S} {V : Coeff (H b) n} (M : Model b V)
    (good : V.Good) (p : I → (H b).Mark) (cp : ContinuousOn p (Ioi 0))
    (z : I → ℂ) (cz : ContinuousOn z (Ioi 0)) {y : b.Y.Pt}
    (lim : Tendsto (wet b ∘ p) (𝓝[>] 0) (𝓝 y)) (nz : y M.L.a ≠ 0)

include cp lim nz good

theorem interior_regular (ne : y b.t ≠ 0) : Regular (M.localPeriod ∘ p) z (𝓝[>] 0) := by
  obtain ⟨v,rfl⟩ : y ∈ range b.star.loc.pt := by rw [b.star.range_pt];exact ne
  have basis := nhdsGT_basis_Ioc_of_exists_gt ⟨(1:I),zero_lt_one⟩
  have := basis.neBot_iff.mpr (fun h => nonempty_Ioc.mpr h)
  obtain ⟨x,hx,h⟩ := mark_tendsto (a := p) (by
      intro s m
      obtain ⟨t,ht,u⟩ := basis.mem_iff.mp m
      exact ⟨_,basis.mem_of_mem ht,isPreconnected_Ioc,u⟩)
    (eventually_nhdsWithin_of_forall (isOpen_Ioi.continuousOn_iff.mp cp))
    (b.star.openImm.isOpenEmbedding.tendsto_nhds_iff.mpr lim)
  have valid : M.Valid x := by
    rw [← hx] at nz
    exact nz
  refine ⟨0,IsNilpotent.zero,1,M.localPeriod x,?_⟩
  apply ((M.local_cont good valid).tendsto.comp h).congr
  intro i
  have eq : waveUnit (0 : Matrix n n ℂ) (-z i) = 1 := by
    apply Units.ext
    simp [waveUnit,wave]
  rw [eq,one_mul,one_mul]

include cz in
theorem regular (rat : y b.t = 0 → Tendsto (fun i => Puiseux.q (z i) /
    (H b).eval (p i) (t b)) (𝓝[>] 0) (𝓝 1)) :
    Regular (M.localPeriod ∘ p) z (𝓝[>] 0) := by
  by_cases hy : y b.t = 0
  case neg => exact M.interior_regular good p cp z lim nz hy
  let := Fintype.ofFinite b.ι
  let D := Classical.choice (coordinates b hy nz)
  obtain ⟨a,ha⟩ := D.lift
  obtain ⟨T,h⟩ := M.patch D ha good
  have cp' : ∀ᶠ i in 𝓝[>] (0:I), ContinuousAt p i :=
    eventually_nhdsWithin_of_forall (isOpen_Ioi.continuousOn_iff.mp cp)
  have cz' : ∀ᶠ i in 𝓝[>] (0:I), ContinuousAt z i :=
    eventually_nhdsWithin_of_forall (isOpen_Ioi.continuousOn_iff.mp cz)
  have e : Continuous (fun x : (H b).Mark => (H b).eval x (t b)) :=
    (Sol.continuous_apply _).comp (H b).loc.continuous
  obtain ⟨v,k,hk,hv⟩ := correct ((cp'.and cz').mono fun i ci =>
    ⟨e.continuousAt.comp ci.1,ci.2,(b.star.inlet.unit.map ((H b).eval (p i))).ne_zero⟩) (rat hy)
  obtain ⟨x,hx,tv,a'⟩ := D.track ha cp' lim hy v hv
  obtain ⟨U,u⟩ := align V.toArithmeticSystem a'
  apply h.regular (GeneralLinearGroup.map (algebraMap ℚ ℂ) U) hx tv hk
  have ok : ∀ᶠ i in 𝓝[>] (0:I), M.Valid (p i) :=
    ((Sol.continuous_apply M.L.a).continuousAt.tendsto.comp lim).eventually_ne nz
  filter_upwards [u,ok] with i ui vi
  obtain ⟨eq,rfl⟩ := ui
  have va : M.Valid (a (x i) (v i)) := by
    have m : (H b).eval (a (x i) (v i)) = (H b).eval (p i) := congrArg Sol.toRingHom eq.symm
    unfold Valid;rw [m];exact vi
  exact Units.ext (M.local_shift good eq vi va).symm

end JSP1045.Prym.Lattice.Chart.Model
#print axioms JSP1045.Prym.Lattice.Chart.Model.regular
