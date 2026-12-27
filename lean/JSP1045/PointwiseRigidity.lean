import JSP1045.PointwiseChart

/-! Connect the vertical test to the analytic hypothesis used by descent. -/
noncomputable section
namespace JSP1045
open AlgebraicGeometry Set Module Matrix Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.Groups OAI.NumberTheory.Transcendence.GeometricPeriods
open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.AG
open OAI.AlgebraicGeometry.ZilberPink.Period
open OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates.Direct
open OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
variable {q : Question} {b : q.Space →L[ℂ] B}

theorem pointwise_rigidity (good : q.X.Good)
    (chart : ∀ {x : q.Space} {σ : Root q.a}, InArea q.X q.π q.j σ x → σ.hull x = q.Z →
      ∀ᶠ z in residual (q.Zq σ x), Nonempty (PointwiseChart q b z.val)) :
    q.Rigid := by
  intro ι _ U a f x σ N ho hc ha an fy sect center area eq lift sub rat hm gain
  obtain ⟨g,ag,eg,inv⟩ := lift
  let A := q.Zq σ x
  have : GenericGroup := Light.generic
  have : ConnectedSpace A := isConnected_iff_connectedSpace.mp area.connected
  have : LocallyCompactSpace ↥A := (area_local good area).locallyCompactSpace
  let D := {z ∈ A | Nonempty (PointwiseChart q b z) ∧ (q.X.V.fiber (q.mark z)).mt = q.G σ x}
  have dense : Dense ((Subtype.val : A → q.Space) ⁻¹' D) := by
    apply dense_of_mem_residual
    filter_upwards [chart area eq, (GenericGroup.breeze (charts good area)).eventually_mt]
      with z hz h using ⟨z.prop,hz,h⟩
  have near : ∀ᶠ z in 𝓝[q.Z] x, z ∈ closure D := by
    have mem : A ∈ 𝓝[q.Z] x := eq ▸ area.germ_hull good
    filter_upwards [mem] with z hz
    exact closure_mono (image_preimage_subset Subtype.val D)
      (mem_closure_image continuous_subtype_val.continuousAt (dense ⟨z,hz⟩))
  have zsub : D ⊆ q.Z := fun _ h => eq.subset (area_hull h.1)
  refine relative_motion b (eq ▸ σ.zi_hull area.mem) (eq ▸ σ.zc_hull area.mem)
    (eq.subset (σ.mem_hull area.mem)) ho hc ha an ag eg inv near zsub
    (fun _ h => h.2.1.some.split) ?_
  intro z hz hgu ez lift' reg rank
  have en := generic_flag_rank (q := q) good area sub rat hz.1
  have em : mtRank (q.X.V.fiber (q.mark z)) =
      orbitRank (tangent (q.G σ x)) (q.X.V.fiber (q.mark x)).F := by
    change orbitRank (tangent (q.X.V.fiber (q.mark z)).mt) (q.X.V.fiber (q.mark z)).F = _
    rw [hz.2.2]
    exact generic_flag_rank (q := q) good area le_rfl (rational_sym good area) hz.1
  rw [← en,← em] at gain ⊢
  exact hz.2.1.some.test good ho hgu (an _ hgu) fy sect ez lift' reg hm
    (gain.trans (Nat.add_le_add_right rank _))

end JSP1045
