import JSP1045.MarkBetti
import OAI.NumberTheory.Transcendence.MixedTate.AV.XWeight
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ArchTheory
import OAI.NumberTheory.Transcendence.Groups.Hodge.Dual

/-! Recognition of the logarithmic marked structure as the dual of one-motive
cell cohomology at an arbitrary complex point. The frame is chosen on Betti
cohomology. The de Rham basis is irrelevant for this assertion. -/

noncomputable section
namespace JSP1045.BettiFrame

open AlgebraicGeometry Module Matrix
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Groups
open AGp Geo Cell MumfordTate HomologyPeriods
open scoped TensorProduct

attribute [local instance] expTheory AGp.GeometryTheory.assemblyStep

variable {G : AGp (Sp ℂ)} (d : G.SemiData) {x : G.ratPt} {u : LieG G}
  (hu : G.exp q u = x)

local notation "σ" => RingHom.id ℂ

def cellBasis : (marked d x).cell.BBasis σ 1 (Option (Index G)) :=
  ((marked d x).bettiRule q).basis (Basis.ofEquivFun (rationalLat d hu))

def cellSys : GSys σ (Option (Index G)) :=
  ((marked d x).cell.gsys σ 1 (cellBasis d hu)).dual

theorem cellSys_nori : IsNori σ (cellSys d hu) :=
  .dual (Cell.isNori_gsys σ (cellBasis d hu))

variable [FrameMixed]

def cellFrame : (marked d x).cell.Frames σ 1 (Option (Index G)) :=
  Frames.ofB (cellBasis d hu)

private theorem bettiBasis_dot {L V : Type*} [AddCommGroup L] [AddCommGroup V] [Module ℚ V]
    {j : L →ₗ[ℤ] V} {C : Cell (SchFT ℂ)} {n : Type} [Fintype n] [DecidableEq n]
    (r : AGp.BettiRule q C j) (e : V ≃ₗ[ℚ] (n → ℚ)) (a : L) (w : n → ℂ) :
    (fun i => (e (j a) i : ℂ)) ⬝ᵥ w =
      r.Z ((Frames.ofB (s := σ) (r.basis (Basis.ofEquivFun e))).B w) a := by
  let b := r.basis (Basis.ofEquivFun e)
  let f := Frames.ofB (s := σ) b
  have h (i : n) : r.Z (f.bc i) a = (e (j a) i : ℂ) := by
    refine (r.Z_post (algebraMap ℚ ℂ).toAddMonoidHom (b i) a).trans ?_
    rw [← BettiRule.Q_inc, show b = r.basis (Basis.ofEquivFun e) from rfl, BettiRule.Q_basis_apply]
    rfl
  change _ = r.Z (f.B w) a
  rw [dotProduct_comm, Frames.B_apply]
  simp only [dotProduct, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    h, smul_eq_mul]

theorem cellFrame_dot (a : MarkLat d x) (w : Option (Index G) → ℂ) :
    markVec d hu a ⬝ᵥ w = ((marked d x).bettiRule q).Z ((cellFrame d hu).B w) a :=
  bettiBasis_dot ((marked d x).bettiRule q) (rationalLat d hu) a w

variable [Mixed] [Resolution]

theorem cellFrame_weight (k : ℤ) : ((data d).homology.markedMHS u).W k ≤
    (cellFrame d hu).mhs.dual.W k := by
  rw [MHS.dual_W, Frames.mhs_W]
  by_cases h₀ : 0 ≤ k
  · rw [Frames.W, W_bot_of_neg _ _ _ _ (by omega), Submodule.comap_bot,
      LinearMap.ker_eq_bot.mpr (cellFrame d hu).bijective_B.injective, dotPerp_bot]
    exact le_top
  by_cases h₁ : k = -1
  · subst k
    rw [sub_self]
    intro z hz
    refine mem_dotPerp.mpr fun w hw => weight_one_annihilator d hu (fun a ha => ?_) hz
    exact (cellFrame_dot d hu a w).trans ((marked d x).Z_W_zero σ hw a ha)
  by_cases h₂ : k = -2
  · subst k
    rw [show (-1 : ℤ) - -2 = 1 by decide]
    intro z hz
    refine mem_dotPerp.mpr fun w hw =>
      weight_two_annihilator d hu (fun a ha hb => ?_) hz
    exact (cellFrame_dot d hu a w).trans ((marked d x).Z_W_one σ hw a ha hb)
  change (if k < 0 then (semiW _ k).map incl else ⊤) ≤ _
  rw [ite_eq_left (by omega), semiW, ite_eq_left (by omega), Submodule.map_bot]
  exact bot_le

variable [Extraction]

omit [Mixed] [Resolution] in
theorem cellFrame_hodge (p : ℤ) : ((data d).homology.markedMHS u).F p ≤
    (cellFrame d hu).mhs.dual.F p := by
  rw [MHS.dual_F, Frames.mhs_F]
  by_cases hl : p < 0
  · have hd : ∀ a : (marked d x).cell.ι, 0 ≤ (marked d x).cell.deg a := by
      rintro (a|a)
      · exact zero_le_one
      · exact le_rfl
    rw [Frames.F, Cell.F_eq_bot_of_lt _ _ _ (fun a => by have := hd a; omega),
      Submodule.comap_bot, LinearMap.ker_eq_bot.mpr (cellFrame d hu).bijective_B.injective,
      dotPerp_bot]
    exact le_top
  by_cases hp : p = 0
  · subst p
    rw [sub_zero]
    intro z hz
    refine mem_dotPerp.mpr fun w hw => ?_
    let M := marked d x
    have := M.semi.qp
    have := M.semi.good.connected q
    obtain ⟨f,hf⟩ := M.labels.Z_factor_F σ M.u M.semi.good
      ((Frames.mem_F (cellFrame d hu) w 1).mp hw)
    exact hodge_annihilator d hu f (fun a => (cellFrame_dot d hu a w).trans (hf a)) hz
  change twoStepF _ p ≤ _
  rw [twoStepF, ite_eq_right hl, ite_eq_right hp]
  exact bot_le

theorem cellFrame_eq :
    ((data d).homology.markedMHS u) = (cellFrame d hu).mhs.dual := by
  have h : ((data d).homology.markedMHS u).IsHom (cellFrame d hu).mhs.dual 1 :=
    ⟨((cellSys d hu).isHom_id).rat, fun k => by simpa using cellFrame_weight d hu k,
      fun p => by simpa using cellFrame_hodge d hu p⟩
  exact MHS.action_injective (MonoidHom.ext fun t => Units.ext (by simpa using h.comm t))

omit [FrameMixed] in
theorem cellSys_hodge [ArchTheory] :
    (cellSys d hu).HasMHS (hodgeGauge σ) ((data d).homology.markedMHS u) := by
  rw [cellFrame_eq d hu]
  exact (cellFrame d hu).gsys_hasMHS.dual

end JSP1045.BettiFrame

#print axioms JSP1045.BettiFrame.cellSys_nori
#print axioms JSP1045.BettiFrame.cellFrame_eq
#print axioms JSP1045.BettiFrame.cellSys_hodge
