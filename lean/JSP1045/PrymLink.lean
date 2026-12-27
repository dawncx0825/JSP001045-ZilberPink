module
public import JSP1045.PrymLimit

/-! From a quotient of the limiting Hodge panel to an arithmetic Link.
The transport data concern only the original family, independently
of the chosen quotient and its filtrations. -/
@[expose] public section
noncomputable section
namespace JSP1045.Prym

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink FlagGeneration.CurveDetection
open HodgeMetric Transport Matrix Filter _root_.Topology Coefficients Tangent
open scoped Matrix.Norms.Elementwise unitInterval

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {ι : Type} [Fintype ι] {B : BoundaryPair E ι}
  {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
  [Current] {b : NearbyMark B} {V : PeriodVariation B n}
  {S D U : Hall}

local notation "η" => algebraMap ℚ ℂ
local notation "ρ" => algebraMap ℚ ℚ_[2]

/-- Change from ray markings to nearby markings. The last field compares
the two interior period matrices before any limit is taken. -/
structure RayData (c : BoundaryVariation b V) (g : Pass S B.D)
    (e : Edge D.A U.A) (j : Hom S D) (L : Coeff U n) where
  φ (s : S.Mark) (a : MarkedRay U e (j.pt (S.loc s)).toRingHom) : Matrix n n ℚ
  onto (s a) : Function.Surjective (φ s a).mulVec
  ar (s t a d r) :
    ((c.panel.pull g).tr s t r).val * (φ s a).map ρ =
      (φ t d).map ρ * (L.tr (a.lift 1) (d.lift 1) (a.up d (j.send rfl rfl r))).val
  inertia (s a) :
    (HodgeMetric.turn b V.toArithmeticSystem)⁻¹.val.map ρ * (φ s a).map ρ =
      (φ s a).map ρ * (L.tr (a.lift 1) (a.lift 1) a.inertia).val
  grade (s) : V.Fd (B.base.pt (B.D.loc (g.lift s))) =
    OAI.NumberTheory.Transcendence.IteratedPeriods.standardFiltration L.grade
  path (s a) : ∃ (y : I → B.D.Mark) (τ : I → ℂ),
    Tendsto y (𝓝[>] 0) (𝓝 (g.lift s)) ∧
    Tendsto (fun t => Puiseux.q (τ t)) (𝓝[>] 0) (𝓝 0) ∧
    ∀ᶠ t in 𝓝[>] 0, (φ s a).map η * (L.P (a.lift t)).val =
      (V.P (b.seat (y t) (τ t))).val

variable {e : Edge D.A U.A} {j : Hom S D} {L : Coeff U n}
  {c : BoundaryVariation b V} {g : Pass S B.D} {Y : Panel 2 S m}

def RayData.link (r : RayData c g e j L) (good : V.Good) (wt : V.w = 0)
    (f : (c.panel.pull g).Map Y) (hf : f.Epi) (kill : f.β.map η * c.nc = 0) :
    Link e L j Y where
  dR := f.dR
  filt s p := by
    rw [f.comm,mulVecLin_mul,Submodule.map_comp]
    refine le_trans (Submodule.map_mono ?_) ((f.morph s).map_F p)
    change _ ≤ (c.fiber (g.lift s)).F p
    rw [c.F,r.grade]
    exact le_rfl
  β s a := f.β * r.φ s a
  onto s a := by
    intro x
    obtain ⟨z,rfl⟩ := hf x
    obtain ⟨u,rfl⟩ := r.onto s a z
    exact ⟨u,mulVec_mulVec .. |>.symm⟩
  ar s t a d p := by
    rw [Matrix.map_mul,Matrix.map_mul,← Matrix.mul_assoc,f.ar,Matrix.mul_assoc,
      r.ar s t a d p, Matrix.mul_assoc]
  cmp s a := by
    obtain ⟨y,τ,hy,hτ,hp⟩ := r.path s a
    rw [f.comm]
    refine (limit c good _ kill y τ (g.lift s) hy hτ).congr' ?_
    filter_upwards [hp] with t ht
    rw [Matrix.map_mul,Matrix.mul_assoc,ht]
  turn s a T he := by
    let Q := (HodgeMetric.turn b V.toArithmeticSystem)⁻¹.val
    have eQ : Q.map η = NormedSpace.exp (-c.nc) := by
      rw [Matrix.exp_neg,c.exp_nc]
      change (GeneralLinearGroup.map η (HodgeMetric.turn b V.toArithmeticSystem)⁻¹).val =
        ((GeneralLinearGroup.map η (HodgeMetric.turn b V.toArithmeticSystem)).val)⁻¹
      rw [map_inv]
      simp
    have h : Q * r.φ s a = r.φ s a * T := by
      apply Matrix.map_injective (ρ).injective
      dsimp only
      rw [Matrix.map_mul,Matrix.map_mul,← he]
      exact r.inertia s a
    have z := turn c wt (g.lift s) f.β kill (Y.fiber s).W (f.morph s).map_W Q eQ
    refine ⟨by rw [Matrix.mul_assoc,← h,← Matrix.mul_assoc,z.1],?_⟩
    intro k
    rw [Matrix.map_mul,mulVecLin_mul,Submodule.map_comp]
    refine le_trans (Submodule.map_mono ?_) (z.2 k)
    have inter : SemiconjBy (r.φ s a |>.map η) (T.map η) (Q.map η) := by
      rw [SemiconjBy,← Matrix.map_mul,← Matrix.map_mul,h]
    rintro _ ⟨v,hv,rfl⟩
    change (T.map η - 1)^k *ᵥ v = 0 at hv
    change (Q.map η - 1)^k *ᵥ (r.φ s a).map η *ᵥ v = 0
    rw [mulVec_mulVec,← ((inter.sub_right (SemiconjBy.one_right _)).pow_right k).eq,
      ← mulVec_mulVec,hv,mulVec_zero]

end JSP1045.Prym
#print axioms JSP1045.Prym.RayData.link
