import JSP1045.PrymDivClockAxis
import JSP1045.PrymSectionPanel

/-! Transport the quotient clock residue from one basic ray. Along
analytic paths the cyclotomic factor and the marked transport both
equal one. Along arithmetic paths we retain the cyclotomic factor. -/
noncomputable section
set_option maxHeartbeats 440000
namespace JSP1045.Prym.TwoStep
open Matrix Function OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Groups
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent HodgeMetric
open Lattice.Chart LegendreFamily FlagGeneration.CurveDetection Cusp
open scoped Kronecker
local notation "K" => ℚ_[2]
local notation "ρ" => algebraMap ℚ K
variable [Current] {S D : Hall} {b : CurveInduction S} {o : Hom D b.Y.H}
    {g : Pass D S} {W : Coeff (H b) Ix}
    {n m : Type} [DecidableEq n] [Fintype n] [Fintype m] [DecidableEq m]
    {V : Coeff (H b) n} (R : Model b V)
    {A : D.Mark → Matrix m (n × Ix) ℂ}
    (G : Bank.Rows (b := b) o (R.pair W) A)
    (r : b.x.comp o = g.toHom) (Z : ClockRows b o G.zero W)
    {s t : D.Mark}
    (v : MarkedRay (H b) (Bank.basicEdge b o G.zero) (D.loc s).toRingHom)
    (w : MarkedRay (H b) (Bank.basicEdge b o G.zero) (D.loc t).toRingHom)

include Z r in
lemma clock_scale (q : D.Route (D.loc s) (D.loc t)) :
    ((R.pair W).tr _ _ (v.up w q)).val * (1 ⊗ₖ logMat W v) =
      algebraMap ℤ_[2] K (D.chi 2 q).val •
      ((1 ⊗ₖ logMat W w) * ((R.pair W).tr _ _ (v.up w q)).val) := by
  have a := residue_block Z.good (Z.img t) (Z.sur t) (Z.nonzero t) (Z.nil t) (Bank.basicArc r w)
  dsimp only at a
  rw [Bank.basic_inertia] at a
  have p := scale_path v w q W a.1
  rw [chi_path] at p
  have e : ((R.pair W).tr _ _ (v.up w q)).val =
      algebraMap ℤ_[2] K ((H b).chi 2 (v.up w q)).val •
      ((V.tr _ _ (v.up w q)).val ⊗ₖ (W.tr _ _ (v.up w q)).val) :=
    Coeff.plus_tr_val (R.localCoeff.tensor W) _ _ (v.up w q)
  rw [e]
  rw [Matrix.smul_mul,Matrix.mul_smul,← mul_kronecker_mul,← mul_kronecker_mul,
    Matrix.mul_one,Matrix.one_mul,p,kronecker_smul]
  exact smul_comm .. 

def carries (M : Matrix m m ℚ) : Prop :=
  M.map ρ * ((G.img s).row (Bank.basicArc r v)).map ρ =
    ((G.img s).row (Bank.basicArc r v)).map ρ * (1 ⊗ₖ logMat W v)

variable (F : G.Frame) {M : Matrix m m ℚ}

include Z F in
lemma carry (hv : carries R G r v M) : carries R G r w M := by
  let q := Ray.track s t
  let U := (R.pair W).tr _ _ (v.up w q)
  have a := G.rel (s := s) (t := t) (Bank.basicArc r v) (Bank.basicArc r w) q
  rw [Bank.basic_up] at a
  change _ = ((G.img t).row (Bank.basicArc r w)).map ρ * ((R.pair W).tr _ _ (v.up w q)).val at a
  have move : G.tr s t q = 1 := G.sail F.cont _ _ _
  rw [move,Units.val_one,Matrix.one_mul] at a
  have p := clock_scale R G r Z v w q
  have chi : D.chi 2 q = 1 := D.chi_sail _ _
  rw [chi,Units.val_one,map_one,one_smul] at p
  unfold carries at hv ⊢
  apply mat_cancel_right (mulVec_surjective_iff_isUnit.mpr U.isUnit)
  unfold U
  rw [Matrix.mul_assoc,Matrix.mul_assoc,← p,← Matrix.mul_assoc _ ((R.pair W).tr _ _ _).val,
    ← a,hv]

include Z F in
lemma transport (hv : carries R G r v M) (u y : D.Mark) (q : D.Route (D.loc u) (D.loc y)) :
    (F.panel.tr u y q).val * M.map ρ =
      algebraMap ℤ_[2] K (D.chi 2 q).val • (M.map ρ * (F.panel.tr u y q).val) := by
  obtain ⟨i⟩ := Bank.basic_exists o G.zero (D.loc u)
  obtain ⟨j⟩ := Bank.basic_exists o G.zero (D.loc y)
  have left := carry R G r Z v i F hv
  have right := carry R G r Z v j F hv
  unfold carries at left right
  have a := G.rel (s := u) (t := y) (Bank.basicArc r i) (Bank.basicArc r j) q
  rw [Bank.basic_up] at a
  change _ = ((G.img y).row (Bank.basicArc r j)).map ρ * ((R.pair W).tr _ _ (i.up j q)).val at a
  change (G.tr u y q).val * _ = _ • (_ * (G.tr u y q).val)
  apply mat_cancel_right ((Matrix.surjective_mulVec_map_iff _ ρ).mpr
    ((G.img u).onto (Bank.basicArc r i) (G.onto u)))
  rw [Matrix.smul_mul,Matrix.mul_assoc,Matrix.mul_assoc,a,left,← Matrix.mul_assoc,a,
    Matrix.mul_assoc,clock_scale R G r Z i j q,Matrix.mul_smul,
    ← Matrix.mul_assoc (M.map ρ),right,Matrix.mul_assoc]

end JSP1045.Prym.TwoStep
#print axioms JSP1045.Prym.TwoStep.transport
