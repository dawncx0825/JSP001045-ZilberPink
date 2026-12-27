module
public import JSP1045.PrymGrowth
public import JSP1045.PrymLink

/-! A local criterion for an arithmetic boundary link.
It works on an arbitrary base Hall. Neither a global affine-space
parametrization nor an identification of the weight-zero boundary
with the marked system is required. -/
@[expose] public section
noncomputable section
namespace JSP1045.Prym

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink FlagGeneration.CurveDetection
open HodgeMetric Transport Matrix Filter _root_.Topology Coefficients Tangent
open scoped Matrix.Norms.Elementwise unitInterval

variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
  [Current] {S D U : Hall} {e : Edge D.A U.A} {j : Hom S D} {L : Coeff U n}

local notation "η" => algebraMap ℚ ℂ
local notation "ρ" => algebraMap ℚ ℚ_[2]

/-- A logarithmic extension in markings around the specified edge.
The full limiting period matrix occurs before taking a quotient. -/
structure LogPanel (e : Edge D.A U.A) (j : Hom S D) (L : Coeff U n) where
  A : Panel 2 S n
  N : Matrix n n ℂ
  nil : IsNilpotent N
  W (s p) : (A.fiber s).W p = OAI.NumberTheory.Transcendence.MumfordTate.Spec.mw N p
  F (s p) : (A.fiber s).F p =
    (OAI.NumberTheory.Transcendence.IteratedPeriods.standardFiltration L.grade p).map
      (A.P s).val.mulVecLin
  φ (s : S.Mark) (a : MarkedRay U e (j.pt (S.loc s)).toRingHom) : Matrix n n ℚ
  onto (s a) : Function.Surjective (φ s a).mulVec
  ar (s t a d r) :
    (A.tr s t r).val * (φ s a).map ρ =
      (φ t d).map ρ * (L.tr (a.lift 1) (d.lift 1) (a.up d (j.send rfl rfl r))).val
  inertia (s a) (T : Matrix n n ℚ) :
    (L.tr (a.lift 1) (a.lift 1) a.inertia).val = T.map ρ →
    SemiconjBy ((φ s a).map η) (T.map η) (NormedSpace.exp (-N))
  raw (s a) : ∃ z : I → ℂ,
    Tendsto (fun t => wave N (z t) * (φ s a).map η * (L.P (a.lift t)).val)
      (𝓝[>] 0) (𝓝 (A.P s).val)

def LogPanel.link (p : LogPanel e j L) {Y : Panel 2 S m}
    (f : p.A.Map Y) (hf : f.Epi) (kill : f.β.map η * p.N = 0) :
    Link e L j Y where
  dR := f.dR
  filt s i := by
    rw [f.comm,mulVecLin_mul,Submodule.map_comp,← p.F]
    exact (f.morph s).map_F _
  β s a := f.β * p.φ s a
  onto s a := by
    intro x
    obtain ⟨z,rfl⟩ := hf x
    obtain ⟨u,rfl⟩ := p.onto s a z
    exact ⟨u,mulVec_mulVec .. |>.symm⟩
  ar s t a d r := by
    rw [Matrix.map_mul,Matrix.map_mul,← Matrix.mul_assoc,f.ar,Matrix.mul_assoc,
      p.ar s t a d r, Matrix.mul_assoc]
  cmp s a := by
    obtain ⟨z,hz⟩ := p.raw s a
    rw [f.comm]
    refine (((continuous_fst.matrix_mul continuous_snd).tendsto (f.β.map η,(p.A.P s).val)).comp
      (tendsto_const_nhds.prodMk_nhds hz)).congr fun i => ?_
    change f.β.map η * (wave p.N (z i) * _ * _) = _
    have fixed : f.β.map η * wave p.N (z i) = f.β.map η := by
      rw [wave, exp_fixed_iff (p.nil.smul _),Matrix.mul_smul,kill,smul_zero]
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,fixed,Matrix.map_mul]
  turn s a T he := by
    have inter := p.inertia s a T he
    have fixed : f.β.map η * NormedSpace.exp (-p.N) = f.β.map η := by
      rw [exp_fixed_iff p.nil.neg,Matrix.mul_neg,kill,neg_zero]
    constructor
    · apply Matrix.map_injective (η).injective
      dsimp only
      rw [Matrix.map_mul,Matrix.map_mul,Matrix.mul_assoc,inter.eq,← Matrix.mul_assoc,fixed]
    intro k
    rw [Matrix.map_mul,mulVecLin_mul,Submodule.map_comp]
    refine le_trans (Submodule.map_mono ?_) ((f.morph s).map_W _)
    rw [p.W]
    refine le_trans ?_ (ker_mw p.N k)
    rintro _ ⟨v,hv,rfl⟩
    change (T.map η - 1)^k *ᵥ v = 0 at hv
    change p.N ^ k *ᵥ (p.φ s a).map η *ᵥ v = 0
    have h : (NormedSpace.exp (-p.N) - 1)^k *ᵥ (p.φ s a).map η *ᵥ v = 0 := by
      rw [mulVec_mulVec,← ((inter.sub_right (SemiconjBy.one_right _)).pow_right k).eq,
        ← mulVec_mulVec,hv,mulVec_zero]
    rw [exp_mulVec_pow_iff p.nil.neg,neg_pow,← mulVec_mulVec] at h
    exact (Matrix.mulVec_injective_iff_isUnit.mpr
      ((isUnit_one.neg : IsUnit (-1 : Matrix n n ℂ)).pow k)).eq_iff'
      (Matrix.mulVec_zero _) |>.mp h

end JSP1045.Prym
#print axioms JSP1045.Prym.LogPanel.link
