import JSP1045.PrymDivFactorRay
import JSP1045.PrymDivTateRow

/-! Normalize the one-dimensional Legendre quotient at a marked ray,
simultaneously on periods, rational Betti coordinates, and arithmetic paths. -/
noncomputable section
namespace JSP1045.Prym.Cusp
open Matrix Filter Topology OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Tangent Coefficients LegendreFamily
open FlagGeneration.CurveDetection
open scoped Matrix.Norms.Operator
local notation "η" => algebraMap ℚ ℂ
local notation "ρ" => algebraMap ℚ ℚ_[2]
local notation "Loops" => Path.Homotopic.Quotient
variable [Current] {H U : Hall} {e : Edge H.A U.A} {s : H.Mark}

theorem tate_at (a : MarkedRay U e (H.loc s).toRingHom)
    (Y : ArithmeticSystem 2 U Ix)
    (w : Hom U H) (f : H.A →+* e.A) (b : e.base.comp f = .id _)
    (o : e.loc.comp f = w.ψ)
    {T : GL Ix ℚ} {C : GL Ix ℂ} {P : ℂ → GL Ix ℂ} {G : ℂ → Sq}
    {β : Matrix Unit Ix ℚ}
    (c : Comparison (GeneralLinearGroup.map η T) C P G)
    (hb : β.map η * ((GeneralLinearGroup.map η T).val-1) = 0)
    (hw : β.map η * C.val = tatePeriod • row)
    (inert : (Y.tr _ _ a.inertia)⁻¹.val = T.val.map ρ)
    (geom : ∀ q : Loops (H.loc s) (H.loc s),
      β.map ρ * (Y.tr _ _ (a.up a (H.sail q))).val = β.map ρ) :
    Function.Surjective β.mulVec ∧
    Tendsto (fun z => β.map η * (P z).val) high
      (𝓝 (((Panel.tate 2 H (-1)).P s).val * (dRow H).map (H.eval s))) ∧
    ∃ D : Factor H, ∀ r : H.Route (H.loc s) (H.loc s),
      ((Panel.tate 2 H (-1)).tr s s r).val * β.map ρ =
        β.map ρ * (((D.pull w).system Y).tr _ _ (a.up a r)).val := by
  obtain ⟨nz,hm,fix,lim⟩ := row_data c hb hw
  refine ⟨row_surjective hw,by rw [tate_row]; exact lim,?_⟩
  obtain ⟨D,k⟩ := Factor.tate_ray (H := H) (s := s) a Y _ nz geom
    (by rw [inert]; exact hm) (by rw [inert]; exact fix)
  refine ⟨D,fun r => ?_⟩
  have h := D.edge_up (Hom.id H) w f b o a a r
  change _ = D.tr ((Hom.id H).send rfl rfl r) at h
  rw [Hom.id_send] at h
  rw [Factor.system_val,h,Matrix.mul_smul]
  exact k r

end JSP1045.Prym.Cusp
#print axioms JSP1045.Prym.Cusp.tate_at
