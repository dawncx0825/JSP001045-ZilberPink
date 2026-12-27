import JSP1045.PrymDivTimeInertia
import JSP1045.PrymDivTateFrame
import JSP1045.PrymTailMark

/-! The actual normalized Legendre factor at an arbitrary based normal
ray. Integral scalar correction and the de Rham projection use precisely
the same rational Betti row. -/
noncomputable section
set_option maxHeartbeats 310000
namespace JSP1045.Prym.Cusp
open Matrix Filter _root_.Topology OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Tangent Coefficients LegendreFamily
open FlagGeneration.CurveDetection
open scoped unitInterval Matrix.Norms.Operator
local notation "tail" => 𝓝[>] (0:I)
local notation "η" => algebraMap ℚ ℂ
local notation "ρ" => algebraMap ℚ ℚ_[2]

variable [Current] {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {H U : Hall} {e : Edge H.A U.A} {s : H.Mark} {W : Coeff (line E).H Ix}

omit [Current] in
private lemma onto_row {β : Matrix Unit Ix ℚ} (D : GL Ix ℚ)
    (h : Function.Surjective β.mulVec) : Function.Surjective (β * D.val).mulVec := by
  intro x
  obtain ⟨y,hy⟩ := h x
  refine ⟨(D⁻¹).val *ᵥ y,?_⟩
  rw [mulVec_mulVec,Matrix.mul_assoc,Units.mul_inv,Matrix.mul_one,hy]

theorem Normalized.ray (n : Normalized W) (good : W.Good)
    (p : Pass U (line E).H) (t : p.ψ ((line E).X ()) = e.loc e.t)
    (h : E ≤ H.E) (w : Hom U H) (f : H.A →+* e.A)
    (b : e.base.comp f = .id _) (o : e.loc.comp f = w.ψ)
    (d : MarkedRay U e (H.loc s).toRingHom) :
    ∃ (β : Matrix Unit Ix ℚ) (F : Factor H),
      Function.Surjective β.mulVec ∧
      Tendsto (fun i => β.map η * ((W.pull p).P (d.lift i)).val) tail
        (𝓝 (((Panel.tate 2 H (-1)).P s).val * (dRow H).map (H.eval s))) ∧
      (∀ r : H.Route (H.loc s) (H.loc s),
        ((Panel.tate 2 H (-1)).tr s s r).val * β.map ρ =
          β.map ρ * (((F.pull w).coeff (W.pull p)).tr _ _ (d.up d r)).val) ∧
      β.map ρ * ((W.pull p).tr _ _ d.inertia)⁻¹.val = β.map ρ := by
  obtain ⟨A,T,C,G,β,m,ea,c,hb,hw⟩ := n
  obtain ⟨M,rfl⟩ := meridian_rational m
  obtain ⟨nz,ne,fix,l⟩ := row_data c hb hw
  have tr := time_inertia p t h w f b o d W.toArithmeticSystem m ea
  have hi := high_argument d
  have ct : ∀ᶠ i in tail, ContinuousAt d.ray.z i := by
    filter_upwards [eventually_mem_nhdsWithin] with i k
    exact d.runs.arg.continuousAt ((isOpen_ne_fun
      (continuous_points.mp d.runs.cont e.t) continuous_const).mem_nhds (gate d i k))
  obtain ⟨D,k⟩ := Disk.align W.toArithmeticSystem
    (s := p.lift ∘ d.lift) (t := A ∘ d.ray.z) (by
      filter_upwards [eventually_mem_nhdsWithin,ct,hi.eventually m.cont,tr] with i hi ci mi ri
      exact ⟨p.lift.continuous.continuousAt.comp (isOpen_Ioi.continuousOn_iff.mp d.cont hi),
        mi.comp ci,ri.choose⟩)
  have basis := nhdsGT_basis_Ioc_of_exists_gt ⟨(1:I),zero_lt_one⟩
  have := basis.neBot_iff.mpr (fun h => Set.nonempty_Ioc.mpr h)
  obtain ⟨i,⟨eq,rfl⟩,eq',u⟩ := (k.and tr).exists
  obtain ⟨F,ar⟩ := tate_frame (H := H) (s := s) d (W.toArithmeticSystem.pull p) w f b o
    nz ne fix u (fun q => clock_sail p t h w f b o d q W.toArithmeticSystem)
  refine ⟨_,F,onto_row _ (row_surjective hw),?_,ar,?_⟩
  · rw [tate_row]
    refine (l.comp hi).congr' ?_
    filter_upwards [k] with j hj
    obtain ⟨ej,kj⟩ := hj
    change β.map η * (W.P ((A ∘ d.ray.z) j)).val = _
    rw [good.P_eq _ _ ej,Units.val_mul,kj,Matrix.map_mul,Coeff.pull_P,Matrix.mul_assoc]
    rfl
  · dsimp only at u
    erw [u,map_mul,map_mul,map_inv,Units.val_mul,Units.val_mul,Matrix.map_mul]
    let D := GeneralLinearGroup.map ρ (W.shift _ _ eq)
    change β.map ρ * D.val * ((D⁻¹).val * M.val.map ρ * D.val) = _
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ D.val (D⁻¹).val,
      Units.mul_inv,Matrix.mul_one,fix]
    rfl

end JSP1045.Prym.Cusp
#print axioms JSP1045.Prym.Cusp.Normalized.ray
