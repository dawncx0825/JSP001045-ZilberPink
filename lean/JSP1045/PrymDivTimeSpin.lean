import JSP1045.PrymDivTimeLoop

/-! Read off the actual Legendre coordinate of the inertia route. -/
noncomputable section
namespace JSP1045.Prym.Cusp.Rotor
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Tangent Transport Coefficients LegendreFamily
open scoped unitInterval

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {B : BoundaryPair E Empty}
    (R : Rotor B)

lemma loop_time (s : I) : R.endpoint s (B.open.X none) = R.t s 1 := by
  rw [← B.loc_X]
  exact (DFunLike.congr_fun (R.finish s) (B.X none)).trans (R.read_t s 1)

lemma loop_coeff (s : I) (z : E) : R.endpoint s (algebraMap E B.open.A z) = algebraMap E ℂ z := by
  have h : B.loc.ψ (algebraMap E B.A z) = algebraMap E B.open.A z := B.loc.comm z
  rw [← h]
  exact (DFunLike.congr_fun (R.finish s) (algebraMap E B.A z)).trans
    ((R.point s 1).commutes z)

lemma clock_loop [Current] (g : Hom B.U (line E).H) (tg : g.ψ ((line E).X ()) = B.open.X none)
    {x : (line E).H.Pt} (i : R.u.comp g.ψ = x.toRingHom)
    (p : Path x x) (ht : ∀ s, p s ((line E).X ()) = R.t s 1) :
    send g.ψ i i (B.edge.inertia R.runs) = (line E).H.sail (.mk p) := by
  obtain ⟨q,eq,h⟩ := R.turn
  rw [h]
  refine (send_sail _ _ _ q (p.map (forget (line E).H).continuous) ?_).trans
    (sail_forget _ _)
  intro s
  rw [eq]
  apply (line E).ext_ring
  · intro z
    rw [RingHom.comp_apply,g.comm]
    exact (R.loop_coeff s z).trans ((p s).commutes z).symm
  · rintro ⟨⟩
    rw [RingHom.comp_apply,tg,R.loop_time]
    exact (ht s).symm

end JSP1045.Prym.Cusp.Rotor
#print axioms JSP1045.Prym.Cusp.Rotor.clock_loop
