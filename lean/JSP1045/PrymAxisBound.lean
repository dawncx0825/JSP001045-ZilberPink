import JSP1045.PrymAxisFrame
import JSP1045.PrymAxisSlit

/-! Polynomial bounds for both directions of the de-twisted comparison
on either slit, in the algebraic coordinates of an induction chart. -/
noncomputable section
set_option maxHeartbeats 370000
namespace JSP1045.Prym.Disk
open Matrix OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Analytic Geo
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients GrowthData PurePeriod AG HodgeMetric
open Lattice.Chart Filter _root_.Topology Set
open scoped Matrix.Norms.Operator
variable {S J : Hall} {b : CurveInduction S} [Fintype b.ι]
    {o : Hom J b.Y.H} {k : ℕ} {A : Axes b o (radius b o k)}
    {n : Type} [DecidableEq n] [Fintype n] {V : Coeff (H b) n}
    {X : Type} {g : Growth X} {x : X → J.Mark} {w : X → ℂ}

lemma wave_growth {N : Matrix n n ℂ} (nil : IsNilpotent N)
    {z : X → ℂ} (h : Soft ⊤ g.base z) : g.Mat (fun i => wave N (z i)) := by
  have l (u : ℂ) : wave N u =
      ∑ i ∈ Finset.range (Fintype.card n), (u^i / (i.factorial:ℂ)) • N^i := by
    rw [wave,Grid.exp_of_pow_zero ℂ (Groups.isNilpotent_iff_pow_card.mp (nil.smul u))]
    simp_rw [smul_pow,smul_smul,div_eq_inv_mul]
  simp only [l,div_eq_mul_inv]
  exact Growth.mat_iff_bound.mpr (Growth.bound_iff_soft.mpr
    (Soft.sum fun i _ => ((h.pow _).mul (Soft.const _)).smul (.const _)))

variable [SACoord X] [TopologicalSpace X] [SASpace univ X] (E : Extension A V)

lemma Extension.edges (good : V.Good) (cx : Continuous x)
    (m : Mild b.Y.H g.base (fun i => o.pt (J.loc (x i))))
    (d : ∀ i, ‖w i‖ = rim b o k (x i)) (sq : SA univ w) (cw : Continuous w)
    (s : Bool) (sl : ∀ i, phase s * w i ∈ Complex.slitPlane) :
    g.Pair (fun i => E.F (x i) (w i)) := by
  let z i := slitLog s (w i)
  let p i := A.a (x i) (z i)
  have cz : Continuous z := continuous_iff_continuousAt.mpr fun y =>
    (analytic_slitLog s (sl y)).continuousAt.comp cw.continuousAt
  have eq i : Puiseux.q (z i) = w i := e_slit _ (norm_pos_iff.mp ((d i).symm ▸ A.rim_pos _))
  have lt i : ‖Puiseux.q (z i)‖ < radius b o k (x i) / 2 := by rw [eq,d]; exact A.rim_lt _
  have cp : Continuous p := continuous_iff_continuousAt.mpr fun i =>
    (A.lift (x i) (z i) ((lt i).trans (half_lt_self (A.pos _)))).1.comp (f := fun j => (x j,z j)) (x := i) (cx.prodMk cz).continuousAt
  obtain ⟨hz,sa,mg⟩ := A.slit m d sq s
  have a := good.moderate p cp sa g mg
  have h : g.Pair (fun i => waveUnit E.N (-z i)) :=
    ⟨wave_growth E.nil (show Soft ⊤ g.base z from hz).neg,
      wave_growth E.nil (show Soft ⊤ g.base z from hz).neg.neg⟩
  refine (h.mul a).congr fun i => ?_
  apply Units.ext
  change wave E.N (-z i) * (V.P (A.a (x i) (z i))).val = (E.F (x i) (w i)).val
  rw [E.raw _ _ (lt i).le,← Matrix.mul_assoc,← wave_add,neg_add_cancel,wave_zero,Matrix.one_mul,eq]

end JSP1045.Prym.Disk
#print axioms JSP1045.Prym.Disk.Extension.edges
