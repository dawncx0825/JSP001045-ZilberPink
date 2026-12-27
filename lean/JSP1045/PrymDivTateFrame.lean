import JSP1045.PrymDivTateLimit

/-! Change the sheet of the normalized Tate row before its arithmetic comparison. -/
noncomputable section
namespace JSP1045.Prym.Cusp
open Matrix Filter _root_.Topology OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Tangent Coefficients LegendreFamily
open FlagGeneration.CurveDetection
local notation "η" => algebraMap ℚ ℂ
local notation "ρ" => algebraMap ℚ ℚ_[2]

variable [Current] {H U : Hall} {e : Edge H.A U.A} {s : H.Mark}

theorem tate_frame (a : MarkedRay U e (H.loc s).toRingHom)
    (Y : ArithmeticSystem 2 U Ix)
    (w : Hom U H) (f : H.A →+* e.A) (b : e.base.comp f = .id _) (o : e.loc.comp f = w.ψ)
    {T D : GL Ix ℚ} {β : Matrix Unit Ix ℚ}
    (nz : β.map ρ ≠ 0) (hm : T.val.map ρ ≠ 1) (hb : β.map ρ * T.val.map ρ = β.map ρ)
    (inert : (Y.tr _ _ a.inertia)⁻¹ = GeneralLinearGroup.map ρ (D⁻¹ * T * D))
    (geom : ∀ q : Path.Homotopic.Quotient (H.loc s) (H.loc s),
      Y.tr _ _ (a.up a (H.sail q)) = 1) :
    ∃ F : Factor H, ∀ r : H.Route (H.loc s) (H.loc s),
      ((Panel.tate 2 H (-1)).tr s s r).val * (β * D.val).map ρ =
        (β * D.val).map ρ * (((F.pull w).system Y).tr _ _ (a.up a r)).val := by
  let A := GeneralLinearGroup.map ρ D
  let B := GeneralLinearGroup.map ρ T
  have u : (Y.tr _ _ a.inertia)⁻¹.val = (A⁻¹).val * B.val * A.val := by
    rw [inert,map_mul,map_mul,map_inv,Units.val_mul,Units.val_mul]
  have n : (Y.tr _ _ a.inertia)⁻¹.val ≠ 1 := by
    rw [u]
    intro k
    have t := congrArg (fun C => A.val * C * (A⁻¹).val) k
    simp only [← mul_assoc,Units.mul_inv,one_mul,mul_one] at t
    rw [mul_assoc,Units.mul_inv,mul_one] at t
    exact hm t
  have z : β.map ρ * A.val ≠ 0 := by
    intro k
    have t := congrArg (fun C => C * (A⁻¹).val) k
    simp only [Matrix.mul_assoc,Units.mul_inv,Matrix.mul_one,Matrix.zero_mul] at t
    exact nz t
  have fixed : β.map ρ * A.val * (Y.tr _ _ a.inertia)⁻¹.val = β.map ρ * A.val := by
    change β.map ρ * B.val = β.map ρ at hb
    rw [u,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ A.val (A⁻¹).val,
      Units.mul_inv,Matrix.mul_one,hb]
  obtain ⟨F,k⟩ := Factor.tate_ray (H := H) (s := s) a Y _ z
    (fun q => by rw [geom q,Units.val_one,Matrix.mul_one]) n fixed
  refine ⟨F,fun r => ?_⟩
  have h := F.edge_up (Hom.id H) w f b o a a r
  change _ = F.tr ((Hom.id H).send rfl rfl r) at h
  rw [Hom.id_send] at h
  rw [Factor.system_val,h,Matrix.mul_smul,Matrix.map_mul]
  exact k r

end JSP1045.Prym.Cusp
#print axioms JSP1045.Prym.Cusp.tate_frame
