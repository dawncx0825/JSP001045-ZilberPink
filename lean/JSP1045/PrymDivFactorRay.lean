import JSP1045.PrymDivFactorRow
import JSP1045.PrymDivFactorEdge

/-! On a single marked tangential ray the rank-two quotient becomes
the actual Tate line after twisting. No choice of a global ray field
or of an integral basis of the coinvariant line is required. -/
noncomputable section
namespace JSP1045.Prym.Factor
open Matrix OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection
local notation "K" => ℚ_[2]
local notation "Row" => Matrix Unit (Fin 2) K
local notation "Loops" => Path.Homotopic.Quotient
variable [Current] {H U : Hall} {e : Edge H.A U.A} {s : H.Mark}

theorem tate_ray (a : MarkedRay U e (H.loc s).toRingHom)
    (Y : ArithmeticSystem 2 U (Fin 2)) (β : Row) (nz : β ≠ 0)
    (geom : ∀ q : Loops (H.loc s) (H.loc s),
      β * (Y.tr _ _ (a.up a (H.sail q))).val = β)
    (hm : (Y.tr _ _ a.inertia)⁻¹.val ≠ 1)
    (hb : β * (Y.tr _ _ a.inertia)⁻¹.val = β) :
    ∃ D : Factor H, ∀ r : H.Route (H.loc s) (H.loc s),
      ((ArithmeticSystem.tate 2 H (-1)).tr s s r).val * β =
      algebraMap ℤ_[2] K (D.tr r).val • (β * (Y.tr _ _ (a.up a r)).val) := by
  let X := ArithmeticSystem.tate 2 H (-1)
  let A : H.Route (H.loc s) (H.loc s) →* GL (Fin 2) K := {
    toFun := fun r => Y.tr _ _ (a.up a r)
    map_one' := by
      have h : a.up a (Site.FPath.refl _) = .refl _ := e.up_refl a.runs
      exact (congrArg (Y.tr _ _) h).trans (Y.tr_refl _)
    map_mul' := fun r t => by
      have h : a.up a (t.trans r) = (a.up a t).trans (a.up a r) :=
        e.up_trans a.runs a.runs a.runs _ _
      exact (congrArg (Y.tr _ _) h).trans (Y.tr_trans _ _ _ _ _)
  }
  have hc : Continuous A :=
    (Y.continuous_tr _ _).comp (e.continuous_up a.runs a.runs)
  have proj (r) : ∃ c : K, (X.tr s s r).val * β = c • (β * (A r).val) := by
    apply proportional hm
    · intro h
      apply nz
      simpa only [Matrix.mul_assoc,Units.mul_inv,Matrix.mul_one,Matrix.zero_mul] using
        congrArg (fun B : Row => B * (A r)⁻¹.val) h
    · rw [Matrix.mul_assoc,hb]
    · exact fixed (CyclotomicConjugation.scales (H := H) (x := H.loc s)
        (y := H.loc s) a a r Y) β hb
  obtain ⟨i,j,hij⟩ : ∃ i j, β i j ≠ 0 := by
    by_contra! h
    exact nz (Matrix.ext h)
  let d (r : H.Route (H.loc s) (H.loc s)) :=
    ((X.tr s s r).val * β * (A r)⁻¹.val) i j / β i j
  have recov (r) (c : K) (k : (X.tr s s r).val * β = c • (β * (A r).val)) :
      d r = c := by
    unfold d
    rw [k,Matrix.smul_mul,Matrix.mul_assoc,Units.mul_inv,Matrix.mul_one,
      Matrix.smul_apply,smul_eq_mul,mul_div_cancel_right₀ _ hij]
  have eq (r) : (X.tr s s r).val * β = d r • (β * (A r).val) := by
    obtain ⟨c,k⟩ := proj r
    rw [recov r c k,k]
  have sail (q : Loops (H.loc s) (H.loc s)) : d (H.sail q) = 1 := by
    have t : X.tr s s (H.sail q) = 1 := by
      change scalarPadic Unit ((H.chi 2 (H.sail q)) ^ (-1 : ℤ)) = 1
      rw [Hall.chi_sail,_root_.one_zpow,map_one]
    apply recov
    rw [one_smul,t,Units.val_one,Matrix.one_mul]
    exact (geom q).symm
  let ρ : H.Route (H.loc s) (H.loc s) →* K := {
    toFun := d
    map_one' := by simpa using! sail (.refl _)
    map_mul' := fun r t => by
      apply recov
      rw [map_mul,Site.FPath.mul_def,X.tr_trans s s s,Units.val_mul,Units.val_mul,
        Matrix.mul_assoc,eq t,Matrix.mul_smul,← Matrix.mul_assoc,eq r,
        Matrix.smul_mul,Matrix.mul_assoc,smul_smul,mul_comm (d t)]
  }
  have ct : Continuous ρ := by
    have hx := (Units.continuous_iff.mp (X.continuous_tr s s)).1
    have hy := (Units.continuous_iff.mp hc).2
    exact (((hx.matrix_mul (continuous_const (y := β))).matrix_mul hy).matrix_elem i j).div_const _
  obtain ⟨D,k⟩ := of_loop (H := H) (H.loc s) ρ ct sail
  exact ⟨D,fun r => by rw [k]; exact eq r⟩

end JSP1045.Prym.Factor
#print axioms JSP1045.Prym.Factor.tate_ray
