import JSP1045.PrymDivTimeRotor

/-! Compute the arithmetic inertia as the analytic circular path
in the time coordinate. -/
noncomputable section
namespace JSP1045.Prym.Cusp.Rotor
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Tangent Transport
open scoped unitInterval

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {B : BoundaryPair E Empty} (R : Rotor B)

lemma nonzero : R.a.point 1 B.edge.t ≠ 0 := by
  rw [R.runs.finish,RingHom.comp_apply]
  exact (B.edge.loc_unit.map R.u).ne_zero

lemma unit_end (s : I) : IsUnit ((R.spin s).point 1 B.edge.t) :=
  isUnit_iff_ne_zero.mpr <| by
    change R.point s 1 B.edge.t ≠ 0
    rw [R.read_t,R.ne]
    exact R.nonzero

def endpoint (s : I) := B.edge.unlock _ (R.unit_end s)

lemma finish (s : I) :
    (R.endpoint s).comp B.edge.loc = (R.spin s).point 1 :=
  B.edge.unlock_comp _ _

private lemma sweep {D U : Type} [CommRing D] [CommRing U]
    {e : Edge D U} {x : D →+* ℂ} {u : U →+* ℂ} {a : Ray e.A} (r : e.Runs a x u)
    (W : I → Ray e.A) (b : W 0 = a) (d : W 1 = a.turn 1) (fam : e.Family W)
    (q : I → U →+* ℂ) (qs : ∀ i, (W i).point 0 = x.comp e.base)
    (qf : ∀ i, (q i).comp e.loc = (W i).point 1)
    (qe : ∀ i j, (W i).point j e.t ≠ 0 → Puiseux.q ((W i).z j) = (W i).point j e.t) :
    ∃ p : Path u u, (∀ i, p i = q i) ∧ ∀ [Current], e.inertia r = Tangent.sail p := by
  have cq : Continuous q := by
    apply e.loc_cont
    simp_rw [qf]
    exact fam.cont.comp (show Continuous (fun i : I => (i,(1:I))) from
      continuous_id.prodMk continuous_const)
  have s : q 0 = u := e.loc_ext (by rw [qf,b,r.finish])
  have t : q 1 = u := e.loc_ext (by rw [qf,d]; exact r.finish)
  let p : Path u u := ⟨⟨q,cq⟩,s,t⟩
  refine ⟨p,fun i => rfl,?_⟩
  intro inst
  unfold Edge.inertia
  rw [← Tangent.sail_refl]
  apply e.up_sail _ _ _ _ W b d _ fam
  intro i
  have ct : Continuous (fun j : I => (i,j)) := continuous_const.prodMk continuous_id
  exact ⟨qs i,(qf i).symm,fam.cont.comp ct,
    fam.arg.comp ct.continuousOn (fun _ h => h),qe i⟩

lemma turn [Current] : ∃ p : Path R.u R.u,
    (∀ i, p i = R.endpoint i) ∧ B.edge.inertia R.runs = Tangent.sail p := by
  have e (i j : I) (hj : (R.spin i).point j B.edge.t ≠ 0) :
      Puiseux.q ((R.spin i).z j) = (R.spin i).point j B.edge.t := by
    change R.point i j B.edge.t ≠ 0 at hj
    rw [R.read_t,R.ne] at hj
    change Puiseux.q (R.a.z j + (i:ℝ)) = R.point i j B.edge.t
    rw [Puiseux.q_add,R.runs.exp j hj,R.read_t]
    rfl
  obtain ⟨p,hp,u⟩ := sweep R.runs R.spin R.begin_eq R.end_eq R.family R.endpoint
    R.start R.finish e
  exact ⟨p,hp,u⟩

end JSP1045.Prym.Cusp.Rotor
#print axioms JSP1045.Prym.Cusp.Rotor.turn
