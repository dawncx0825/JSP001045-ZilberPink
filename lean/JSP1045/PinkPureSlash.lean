import JSP1045.PinkPureDetect
import JSP1045.PinkGrowthForms

/-! Translation by rational elements preserves the space of moderate
automorphic sections after passage to a common smaller level. -/
noncomputable section
namespace JSP1045.PinkBridge
open OAI.AlgebraicGeometry.ZilberPink Pink PointedDomain PurePeriod AG
open OAI.NumberTheory.Transcendence Groups Matrix Analytic Set Filter Topology
open scoped Matrix.Norms.Operator
variable {s : PureDomain} {L : FlagLine s} {Γ Δ : Subgroup s.G}
    {f : s.D → L.m → ℂ} {g : s.G}

def slash (L : FlagLine s) (g : s.G) (f : s.D → L.m → ℂ) (x : s.D) :=
  travel L g⁻¹ (f (g • x))

lemma slash_mod (hf : s.Mod f) (g : s.G) :
    s.Mod (fun x => f (g • x)) := by
  obtain ⟨C,n,t⟩ := hf
  refine ⟨|C| * s.size g ^ n,n,fun h => ?_⟩
  dsimp only
  rw [← mul_smul,mul_assoc,← mul_pow]
  exact (t _).trans (mul_le_mul (le_abs_self _)
    (pow_le_pow_left₀ (s.size_nonneg _) (s.size_mul _ _) _) (pow_nonneg (s.size_nonneg _) _)
      (abs_nonneg _))

lemma slash_form (hf : L.Form Γ f) (h : ∀ k ∈ Δ, g * k * g⁻¹ ∈ Γ) :
    L.Form Δ (slash L g f) where
  mem x := by
    have m := (L.mem_smul_iff g⁻¹ (g • x)).mpr (hf.mem (g • x))
    rw [inv_smul_smul] at m
    exact m
  eqvt k hk x := by
    have eq : g • k • x = (g*k*g⁻¹) • g • x := by rw [mul_smul,inv_smul_smul,mul_smul]
    change travel L g⁻¹ (f (g • k • x)) = travel L k (travel L g⁻¹ (f (g • x)))
    rw [eq,hf.eqvt _ (h _ hk)]
    change travel L g⁻¹ (travel L (g*k*g⁻¹) _) = _
    rw [← travel_mul,← travel_mul,← mul_assoc,inv_mul_cancel_left]
  hol x := regAt_const.lit_mulVec ((hf.hol _).comp (s.hol g x))
  moderate := s.mod_iff.mpr ((Soft.const (L.R (s.r g⁻¹))).mulVec
    (s.mod_iff.mp (slash_mod hf.moderate g)))

open JSP1045.PinkGrowth in
lemma slash_reading (hf : L.Form Γ f) (g k : s.G) :
    reading L (slash L g f) k = reading L f (g*k) := by
  apply ratio_eq (spark_ne L k)
  have t := congrArg (travel L g⁻¹) (reading_act hf (g*k))
  rw [spark_mul,map_smul,← travel_mul,inv_mul_cancel,travel_one,mul_smul] at t
  exact t

theorem slash_level (m : PointedDomain) (K : m.Level) {I : Type} [Finite I]
    (g : I → m.moves) (q : ∀ i, (g i).val ∈ m.P.pts ℚ) :
    ∃ J : m.Level, J.val ≤ K.val ∧ DefinedOver.LevelNeat J.val ∧
      ∀ i, ∀ k ∈ m.deck J, g i * k * (g i)⁻¹ ∈ m.deck K := by
  let r (i) : m.P.pts ℚ := ⟨_,q i⟩
  have h : (K.val : Set m.P.af) ∩ ⋂ i, (fun x => m.P.diag (r i) * x *
      (m.P.diag (r i))⁻¹) ⁻¹' (K.val : Set m.P.af) ∈ 𝓝 1 := by
    refine inter_mem (QGrp.Level.nhds K) (iInter_mem.mpr fun i => ?_)
    apply ((continuous_const.mul continuous_id).mul continuous_const).continuousAt.preimage_mem_nhds
    change (K.val : Set m.P.af) ∈ 𝓝 (m.P.diag (r i) * 1 * (m.P.diag (r i))⁻¹)
    rw [mul_one,mul_inv_cancel]
    exact QGrp.Level.nhds K
  obtain ⟨J,nj,sub⟩ := QGrp.exists_small_neat h
  refine ⟨J,fun _ c => (sub c).1,nj,fun i k hk => ?_⟩
  obtain ⟨_,b,c⟩ := (mem_Gamma k.val).mp hk
  let v : m.P.pts ℚ := ⟨k.val,b⟩
  have d : m.P.diag (r i * v * (r i)⁻¹) ∈ K.val := by
    rw [map_mul,map_mul,map_inv]
    exact mem_iInter.mp (sub c).2 i
  exact (mem_Gamma _).mpr ⟨(g i * k * (g i)⁻¹).property,(r i * v * (r i)⁻¹).property,d⟩

end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.slash_form
#print axioms JSP1045.PinkBridge.slash_reading
#print axioms JSP1045.PinkBridge.slash_level
