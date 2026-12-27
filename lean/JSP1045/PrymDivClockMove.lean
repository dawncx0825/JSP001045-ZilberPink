import JSP1045.PrymDivClockShift

/-! The integral scalar correction obtained on one section of the face
is valid for all other sections, after arbitrary changes of base. -/
noncomputable section
set_option maxHeartbeats 310000
namespace JSP1045.Prym.Cusp.ClockMap
open Matrix Filter _root_.Topology OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Tangent Transport Coefficients LegendreFamily
open FlagGeneration.CurveDetection
open scoped unitInterval Matrix.Norms.Operator
local notation "tail" => 𝓝[>] (0:I)
local notation "η" => algebraMap ℚ ℂ
local notation "ρ" => algebraMap ℚ ℚ_[2]
variable [Current] {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {S D U : Hall} {e : Edge S.A U.A} {v : Edge D.A U.A}
    {s : S.Mark} {t : D.Mark} {p : Pass U (LegendreFamily.line E).H}
    {W : Coeff (LegendreFamily.line E).H Ix} (A : ClockMap e p) (B : ClockMap v p)
    {a : MarkedRay U e (S.loc s).toRingHom} {d : MarkedRay U v (D.loc t).toRingHom}
    (g : Hom D S) (w : Hom U S) (f : S.A →+* e.A) (j : S.A →+* v.A)
    (u : e.base.comp f = (Hom.id S).ψ) (z : e.loc.comp f = w.ψ)
    (k : v.base.comp j = g.ψ) (r : v.loc.comp j = w.ψ)

omit [Current] in
private lemma twist_matrix {X : ArithmeticSystem 2 U Ix}
    {i b : U.Mark} (F : Factor U) (M : GL Ix ℚ)
    {q : U.Route (U.loc i) (U.loc i)} {p : U.Route (U.loc b) (U.loc b)}
    (scalar : F.tr q = F.tr p)
    (eq : X.tr i i q * GeneralLinearGroup.map ρ M =
      GeneralLinearGroup.map ρ M * X.tr b b p) :
    ((F.system X).tr i i q).val * M.val.map ρ =
      M.val.map ρ * ((F.system X).tr b b p).val := by
  rw [Factor.system_val,Factor.system_val,scalar,Matrix.smul_mul,Matrix.mul_smul]
  exact congrArg (fun C : Matrix Ix Ix ℚ_[2] => algebraMap ℤ_[2] ℚ_[2] (F.tr p).val • C)
    (congrArg Units.val eq)

include u z k r in
theorem move (good : W.Good) (F : Factor S)
    {β : Matrix Unit Ix ℚ} (m : TateMark ((F.pull w).coeff (W.pull p)) s a β)
    (h : A.ray a = B.ray d) :
    ∃ γ, TateMark ((F.pull w).coeff (W.pull p)) t d γ := by
  let l := A.same_loc a B d h 1 zero_lt_one
  let M := W.shift _ _ l
  let L := (F.pull w).coeff (W.pull p)
  refine ⟨β * M.val,?_,?_,fun q => ?_,?_⟩
  · intro x
    obtain ⟨y,hy⟩ := m.onto x
    refine ⟨(M⁻¹).val *ᵥ y,?_⟩
    rw [mulVec_mulVec,Matrix.mul_assoc,Units.mul_inv,Matrix.mul_one,hy]
  · refine m.cmp.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with i hi
    change β.map η * ((W.pull p).P (a.lift i)).val = _
    rw [A.shift_period a B d h good l i hi,Matrix.map_mul,Matrix.mul_assoc]
    rfl
  · obtain ⟨q',eq,chi,scalar⟩ := A.conjugacy a B d g F q h l W.toArithmeticSystem
    have eχ : (Panel.tate 2 D (-1)).tr t t q = (Panel.tate 2 S (-1)).tr s s q' := by
      change scalarPadic Unit (D.chi 2 q ^ (-1:ℤ)) = scalarPadic Unit (S.chi 2 q' ^ (-1:ℤ))
      rw [chi]
    have sc : (F.pull w).tr (a.up a q') = (F.pull w).tr (d.up d q) := by
      rw [F.edge_up (Hom.id S) w f u z a a q',F.edge_up g w j k r d d q]
      change F.tr ((Hom.id S).send rfl rfl q') = _
      rw [Hom.id_send]
      exact scalar
    have tr : (L.tr _ _ (a.up a q')).val * M.val.map ρ =
        M.val.map ρ * (L.tr _ _ (d.up d q)).val :=
      twist_matrix (X := W.toArithmeticSystem.pull p) (F.pull w) M sc eq
    rw [eχ,Matrix.map_mul,← Matrix.mul_assoc,m.ar q',Matrix.mul_assoc,tr,Matrix.mul_assoc]
  · have sc : (F.pull w).tr a.inertia = (F.pull w).tr d.inertia := by
      rw [F.edge_inertia w f z a,F.edge_inertia w j r d]
    have tr : (L.tr _ _ a.inertia).val * M.val.map ρ =
        M.val.map ρ * (L.tr _ _ d.inertia).val :=
      twist_matrix (X := W.toArithmeticSystem.pull p) (F.pull w) M sc
        (A.projected_inertia a B d h l W.toArithmeticSystem)
    rw [Matrix.map_mul,Matrix.mul_assoc,← tr,← Matrix.mul_assoc,m.fixed]

end JSP1045.Prym.Cusp.ClockMap
#print axioms JSP1045.Prym.Cusp.ClockMap.move
