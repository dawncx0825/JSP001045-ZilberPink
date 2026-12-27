import JSP1045.PrymLimitUnique
import JSP1045.PrymLocal

/-! Canonical rational marking of an approaching path. Its projection
to any quotient annihilating the residue converges without untwisting. -/
noncomputable section
set_option maxHeartbeats 240000
namespace JSP1045.Prym.FaceLimit
open Matrix OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients HodgeMetric FlagGeneration.CurveDetection
open Filter _root_.Topology Lattice.Chart
open scoped unitInterval Matrix.Norms.Elementwise
local notation "η" => algebraMap ℚ ℂ
local notation "tail" => 𝓝[>] (0:I)

variable {S : Hall} {b : CurveInduction S} {y : b.Y.Pt}
    {n m : Type} [DecidableEq n] [Fintype n]
    {P : (H b).Mark → GL n ℂ} {N : Matrix n n ℂ} {C : GL n ℂ}
    (h : FaceLimit b y P N C) {p : I → (H b).Mark} {z : I → ℂ} (k : Approach b p z y)

def mark (h : FaceLimit b y P N C) (k : Approach b p z y) := (h k).choose

lemma limit (h : FaceLimit b y P N C) (k : Approach b p z y) :
    Tendsto (fun i => waveUnit N (-z i) * GeneralLinearGroup.map η (h.mark k) * P (p i))
      tail (𝓝 C) := (h k).choose_spec

lemma unique (h : FaceLimit b y P N C) (k : Approach b p z y) (nil : IsNilpotent N)
    (U : GL n ℚ)
    (t : Tendsto (fun i => waveUnit N (-z i) * GeneralLinearGroup.map η U * P (p i))
      tail (𝓝 C)) : h.mark k = U := by
  have basis := nhdsGT_basis_Ioc_of_exists_gt ⟨(1:I),zero_lt_one⟩
  have := basis.neBot_iff.mpr (fun h => Set.nonempty_Ioc.mpr h)
  exact Units.map_injective (Matrix.map_injective (algebraMap ℚ ℂ).injective)
    (frame_unique nil (P := P ∘ p) (h.limit k) t)

lemma change (h : FaceLimit b y P N C) (k : Approach b p z y) (nil : IsNilpotent N)
    {q : I → (H b).Mark} (j : Approach b q z y) (U : GL n ℚ)
    (e : ∀ᶠ i in tail, P (q i) = GeneralLinearGroup.map η U * P (p i)) :
    h.mark k = h.mark j * U := by
  apply h.unique k nil
  apply (h.limit j).congr'
  filter_upwards [e] with i hi
  rw [hi,map_mul,mul_assoc,mul_assoc,mul_assoc]

lemma project (h : FaceLimit b y P N C) (k : Approach b p z y) (nil : IsNilpotent N)
    (β : Matrix m n ℚ) (kill : β.map η * N = 0) :
    Tendsto (fun i => (β * (h.mark k).val).map η * (P (p i)).val) tail
      (𝓝 (β.map η * C.val)) := by
  refine (((continuous_fst.matrix_mul continuous_snd).tendsto (β.map η,C.val)).comp
    (tendsto_const_nhds.prodMk_nhds (Units.continuous_val.tendsto _ |>.comp (h.limit k)))).congr ?_
  intro i
  change β.map η * (wave N (-z i) * (h.mark k).val.map η * (P (p i)).val) = _
  have fixed : β.map η * wave N (-z i) = β.map η := by
    rw [wave,exp_fixed_iff (nil.smul _),Matrix.mul_smul,kill,smul_zero]
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,fixed,Matrix.map_mul]

end JSP1045.Prym.FaceLimit
#print axioms JSP1045.Prym.FaceLimit.project
#print axioms JSP1045.Prym.FaceLimit.change
