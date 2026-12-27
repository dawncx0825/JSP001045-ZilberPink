import JSP1045.PinkJacobiTarget

/-! The ratio of the sup norms of the two blocks is independent of
the choice of a homogeneous lift. -/
noncomputable section
namespace JSP1045.PinkBridge
open OAI.NumberTheory.Transcendence Analytic AlgebraicGeometry.PSpace Filter Topology
variable {I : Type} [Fintype I] {p : CP (BlockIndex I)} {v : BlockIndex I → ℂ}

def blockNorm (v : BlockIndex I → ℂ) (e : Bool) := ‖fun i : I × I => v (e,i)‖
def balance (p : CP (BlockIndex I)) : ℝ :=
  blockNorm (exists_rep p).choose true / blockNorm (exists_rep p).choose false

lemma balance_eq (hr : Rep p v) : balance p = blockNorm v true / blockNorm v false := by
  obtain ⟨a,ha⟩ := hr.exists_unit_smul (exists_rep p).choose_spec
  have e (b : Bool) : blockNorm (exists_rep p).choose b = ‖a.val‖ * blockNorm v b := by
    rw [← ha]
    exact norm_smul a.val (fun i : I × I => v (b,i))
  rw [balance,e,e,mul_div_mul_left _ _ (norm_ne_zero_iff.mpr a.ne_zero)]

lemma block_pos (hr : Rep p v) {b : Bool} (h : ∃ i j : I, InChart p (b,i,j)) :
    0 < blockNorm v b := by
  obtain ⟨i,j,h⟩ := h
  exact norm_pos_iff.mpr fun e => (isUnit_iff_ne_zero.mp (hr.inChart_iff.mp h)) (congrFun e (i,j))

lemma balance_cont (h : ∃ i j : I, InChart p (false,i,j)) : ContinuousAt balance p := by
  obtain ⟨w,hw,_,e⟩ := CP.exists_regAt_rep (p := id) (k := .hol)
    (t := p) regAt_id (exists_rep p).choose_spec
  have c (b : Bool) : ContinuousAt (fun x => blockNorm (w x) b) p :=
    (continuousAt_pi.mpr fun i : I × I => (hw.apply (b,i)).continuousAt).norm
  exact ((c true).div (c false) (block_pos e.self_of_nhds h).ne').congr
    (e.mono fun _ r => (balance_eq r).symm)

variable {L : Type} [Finite L]
lemma balance_pos (y : fibreOpen L I) (l : L) : 0 < balance (y.val.2 l) :=
  div_pos (block_pos (exists_rep _).choose_spec (y.property l true))
    (block_pos (exists_rep _).choose_spec (y.property l false))

lemma balance_fibre (l : L) :
    Continuous (fun y : fibreOpen L I => balance (y.val.2 l)) :=
  continuous_iff_continuousAt.mpr fun y =>
    (balance_cont (y.property l false)).comp (f := fun y : fibreOpen L I => y.val.2 l) (x := y)
      (((continuous_apply l).comp continuous_subtype_val.snd).continuousAt)

end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.balance_fibre
#print axioms JSP1045.PinkBridge.balance_pos
