import JSP1045.PrymRayResidue
import JSP1045.PrymDivFactorEdge

/-! Arithmetic action and cyclotomic relation at a specialization of
the marked chart. The scalar twist does not change the conjugation law. -/
noncomputable section
namespace JSP1045.Prym.Ray
open Matrix Function OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection
local notation "K" => ℚ_[2]

variable [Current] {H U V : Hall} {E : Edge H.A U.A} {m : Type} [Fintype m] [DecidableEq m]
    (B : ArithmeticSystem 2 U m) (g : Pass V H) (s : V.Mark)
    (b : At (U := U) (H := H) E (g.lift s))

def action : V.Route (V.loc s) (V.loc s) →* GL m K where
  toFun r := B.tr _ _ (b.up b (g.sendLift s s r))
  map_one' := by
    have e := g.toHom.send_dock (g.loc_lift s).symm (g.loc_lift s).symm rfl
    rw [V.dock_rfl,H.dock_rfl] at e
    change move B _ _ b b (g.sendLift s s (.refl _)) = _
    rw [Pass.sendLift,e,refl]
  map_mul' r t := by
    change move B _ _ b b (g.sendLift s s (t.trans r)) = _
    rw [Pass.sendLift,g.toHom.send_trans _ (g.loc_lift s).symm,trans B _ _ _ b b b]
    rfl

lemma continuous_action : Continuous (action B g s b) :=
  (B.continuous_tr _ _).comp ((E.continuous_up b.runs b.runs).comp
    (g.toHom.continuous_send (g.loc_lift s).symm (g.loc_lift s).symm))

lemma action_scale (D : Factor U) {N : Matrix m m K}
    (inert : (B.tr _ _ b.inertia)⁻¹.val = 1 + N) (nil : N * N = 0)
    (r : V.Route (V.loc s) (V.loc s)) :
    ∃ c : K, c ≠ 0 ∧ (action (D.system B) g s b r).val * N =
      c • (N * (action (D.system B) g s b r).val) := by
  obtain ⟨c,nz,e⟩ := ray_scale b B N inert nil (g.sendLift s s r)
  refine ⟨c,nz,?_⟩
  change ((D.system B).tr _ _ (b.up b (g.sendLift s s r))).val * N =
    c • (N * ((D.system B).tr _ _ (b.up b (g.sendLift s s r))).val)
  rw [D.system_val,Matrix.smul_mul,Matrix.mul_smul,e,smul_comm]

lemma nil_at {t : H.Mark} (a : At (U := U) (H := H) E t) {N : Matrix m m K}
    (inert : (B.tr _ _ a.inertia)⁻¹.val = 1 + N) (nil : N * N = 0) :
    ((B.tr _ _ b.inertia)⁻¹.val - 1) * ((B.tr _ _ b.inertia)⁻¹.val - 1) = 0 := by
  obtain ⟨c,e⟩ := residue_trans B a b inert nil
  let T := move B t (g.lift s) a b (track t (g.lift s))
  have h : T⁻¹.val * (T.val * (N * T⁻¹.val)) = N * T⁻¹.val := by
    rw [← Matrix.mul_assoc,Units.inv_mul,Matrix.one_mul]
  have z : N * (N * T⁻¹.val) = 0 := by rw [← Matrix.mul_assoc,nil,Matrix.zero_mul]
  change _ = c • (T.val * N * T⁻¹.val) at e
  rw [e,Matrix.smul_mul,Matrix.mul_smul]
  simp only [Matrix.mul_assoc,h,z,Matrix.mul_zero,smul_zero]

end JSP1045.Prym.Ray
#print axioms JSP1045.Prym.Ray.action_scale
#print axioms JSP1045.Prym.Ray.nil_at
