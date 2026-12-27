module
public import JSP1045.PrymAnchor
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.NilpotentExponential
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.UntwistVariation
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.TurnLog
public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.RWeight

/-! Weight and limit estimates for a quotient of a weight-zero boundary.
The convention is that a positive geometric loop has matrix exp(-N).
The limit may be taken along a moving point of the boundary. -/
@[expose] public section
noncomputable section

namespace JSP1045.Prym
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink FlagGeneration.CurveDetection
open HodgeMetric Transport Matrix Filter _root_.Topology
open scoped Matrix.Norms.Elementwise

variable {n m : Type} [DecidableEq n] [Fintype n]
local notation "η" => algebraMap ℚ ℂ

/-- Kernel growth in the zero-centered monodromy filtration. -/
theorem ker_mw (N : Matrix n n ℂ) (k : ℕ) :
    LinearMap.ker (N^k).mulVecLin ≤
      OAI.NumberTheory.Transcendence.MumfordTate.Spec.mw N ((k:ℤ)-1) := by
  intro v hv
  change N^k *ᵥ v = 0 at hv
  cases k with
  | zero =>
    simp at hv
    rw [hv]
    exact zero_mem _
  | succ k =>
    simpa only [pow_zero,one_mulVec] using
      (OAI.NumberTheory.Transcendence.MumfordTate.Spec.mem_mw
        (v := v) (N := N) (a := ((k+1:ℕ):ℤ)-1) (k := k) (j := 0)
        (by omega) (by simpa using hv))

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {ι : Type} [Fintype ι] {B : BoundaryPair E ι}
  [Tangent.Current] {b : NearbyMark B} {V : PeriodVariation B n}

def frame (c : BoundaryVariation b V) : UntwistedFrame b V where
  N := c.N
  nc := c.nc
  map := rfl
  nil := c.nil
  expN := c.exp
  F := c.untwist
  res y := by rw [c.zero]; exact c.residue y
  hol := c.analytic
  raw := c.raw

variable (c : BoundaryVariation b V)

/-- The weight and invariance clauses of Link.turn require no
choice of a Jordan basis. The matrix β represents a quotient of the
limit mixed Hodge structure on which the logarithm vanishes. -/
theorem turn (wt : V.w = 0) (y : B.D.Mark)
    (β : Matrix m n ℚ) (kill : β.map η * c.nc = 0)
    (W : ℤ → Submodule ℂ (m → ℂ))
    (hom : ∀ a, ((c.fiber y).W a).map (β.map η).mulVecLin ≤ W a)
    (T : Matrix n n ℚ) (ht : T.map η = NormedSpace.exp (-c.nc)) :
    β * T = β ∧ ∀ k : ℕ, (LinearMap.ker ((T.map η - 1)^k).mulVecLin).map
        (β.map η).mulVecLin ≤ W ((k:ℤ)-1) := by
  constructor
  · apply Matrix.map_injective (η).injective
    beta_reduce
    rw [Matrix.map_mul,ht,exp_fixed_iff c.nil_nc.neg,Matrix.mul_neg,kill,neg_zero]
  intro k
  refine le_trans (Submodule.map_mono ?_) (hom _)
  rw [c.W,wt,sub_zero]
  intro v hv
  change (T.map η - 1)^k *ᵥ v = 0 at hv
  rw [ht,exp_mulVec_pow_iff c.nil_nc.neg,neg_pow,← mulVec_mulVec] at hv
  apply ker_mw c.nc k
  change c.nc ^ k *ᵥ v = 0
  simpa using (Matrix.mulVec_injective_iff_isUnit.mpr
    ((isUnit_one.neg : IsUnit (-1 : Matrix n n ℂ)).pow k)).eq_iff'
    (Matrix.mulVec_zero _) |>.mp hv

/-- After taking coinvariants, the period along a moving marked ray
converges to the projected limit, with no bound on the argument. -/
theorem limit [Fintype m] (good : V.Good) (β : Matrix m n ℂ) (kill : β * c.nc = 0)
    {α : Type} {l : Filter α} (y : α → B.D.Mark) (τ : α → ℂ) (s : B.D.Mark)
    (hy : Tendsto y l (𝓝 s)) (hz : Tendsto (fun t => Puiseux.q (τ t)) l (𝓝 0)) :
    Tendsto (fun t => β * (V.P (b.seat (y t) (τ t))).val) l (𝓝 (β * (c.P s).val)) := by
  have h : Tendsto (fun t => (c.untwist (y t) (Puiseux.q (τ t))).val) l
      (𝓝 (c.untwist s 0).val) :=
    ((frame c).center_cont good s).tendsto.comp (hy.prodMk_nhds hz)
  rw [c.zero] at h
  refine (((continuous_fst.matrix_mul continuous_snd).tendsto (β,(c.P s).val)).comp
    (tendsto_const_nhds.prodMk_nhds h)).congr' ?_
  have small : ∀ᶠ t in l, ‖Puiseux.q (τ t)‖ < 2 * b.rad (y t) :=
    hz.norm.eventually_lt (tendsto_const_nhds.mul ((b.continuous_rad.tendsto _).comp hy))
      (by rw [norm_zero]; exact mul_pos two_pos (b.pos _))
  filter_upwards [small] with t ht
  have fixed : β * NormedSpace.exp (τ t • c.nc) = β := by
    rw [exp_fixed_iff (c.nil_nc.smul _),Matrix.mul_smul,kill,smul_zero]
  rw [c.raw _ _ ht.le,← Matrix.mul_assoc,← BoundaryVariation.nc,fixed]
  rfl

end JSP1045.Prym
#print axioms JSP1045.Prym.turn
#print axioms JSP1045.Prym.limit
