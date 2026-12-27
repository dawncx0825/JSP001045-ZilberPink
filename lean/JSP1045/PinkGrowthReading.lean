import JSP1045.PinkGrowthPhase
import JSP1045.PinkJacobiTravel

/-! A global projective lift which need not be continuous. Its norm is
continuous and its scalar continuation is regular along flow rays. -/
noncomputable section
namespace JSP1045.PinkGrowth
open OAI.AlgebraicGeometry.ZilberPink Pink PurePeriod
open OAI.NumberTheory.Transcendence Analytic Matrix Set Filter Topology
open scoped Matrix.Norms.Operator
open JSP1045.PinkBridge JSP1045.Jacobi _root_.AlgebraicGeometry.PSpace

variable {s : PureDomain} {L : FlagLine s} {Γ : Subgroup s.G} (F : FormSystem L Γ)

def coeff (x : s.D) (i : F.J) := reading L (F.f i).val (s.move x)

theorem coeff_smul {g : s.G} {x : s.D} (e : g • s.o = x) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ i, reading L (F.f i).val g = c * coeff F x i := by
  obtain ⟨c,b,t⟩ := spark_unit L (e.trans (s.move_o x).symm)
  refine ⟨c,b,fun i => ?_⟩
  apply smul_left_injective ℂ (spark_ne L g)
  dsimp only
  rw [reading_act (L.form _),mul_comm,mul_smul,t,coeff,reading_act (L.form _),s.move_o,e]

theorem coeff_inv (k) (hk : k ∈ Γ) (x : s.D) :
    ∃ c : ℂ, ‖c‖ ≤ 1 ∧ coeff F x = c • coeff F (k • x) := by
  obtain ⟨c,h,e⟩ := coeff_smul F (g := k*s.move x) (x := k • x) (by rw [mul_smul,s.move_o])
  refine ⟨c,h.le,funext fun i => ?_⟩
  exact (reading_eqvt (L.form _) k hk (s.move x)).symm.trans (e i)

theorem coeff_rep {x : s.D} {j : F.J} (h : (F.f j).val x ≠ 0) :
    Rep (F.map x) (coeff F x) := by
  have hn : (F.f j).val (s.move x • s.o) ≠ 0 := by rwa [s.move_o]
  have ne : coeff F x j ≠ 0 := fun e => hn
    ((reading_act (L.form (F.f j)) (s.move x)).symm.trans ((congrArg (· • spark L (s.move x)) e).trans
      (zero_smul ..)))
  have q : coeff F x = coeff F x j • FormList.affine F.f j x := by
    funext i
    simpa only [s.move_o,coeff,Pi.smul_apply,smul_eq_mul,FormList.affine] using
      reading_ratio (L.form (F.f i)) (L.form (F.f j)) (s.move x) hn
  rw [q,FormSystem.map,FormList.project_eq F.f h]
  exact CP.rep_smul (CP.rep_proj (FormList.affine_ne _ h)) ne

theorem coeff_travel {size : s.G → ℝ} {B : ℝ} {g : s.G}
    (r : Ray L size B g) {p : ℂ → s.D} (e : ∀ z : ℂ, -1 < z.re → r.l z • s.o = p z)
    {C : ℝ} (pos : 1 ≤ C) (b : B ≤ C) :
    Travel (coeff F) (fun _ => 1) p C := by
  classical
  have a (z : ℂ) : ∃ c : ℂ, ‖c‖ = 1 ∧ (-1 < z.re →
      ∀ i, reading L (F.f i).val (r.l z) = c * coeff F (p z) i) := by
    by_cases h : -1 < z.re
    · obtain ⟨c,t,w⟩ := coeff_smul F (e z h)
      exact ⟨c,t,fun _ => w⟩
    · exact ⟨1,norm_one,fun l => (h l).elim⟩
  choose c hc hc' using a
  have n : c 1 ≠ 0 := norm_ne_zero_iff.mp (by rw [hc]; exact one_ne_zero)
  let u (z) := (c 1)⁻¹ * ((r.b z ⬝ᵥ spark L (r.l z)) * c z)
  refine ⟨zero_le_one.trans pos,u,by unfold u; rw [r.one,r.normalized,one_mul,inv_mul_cancel₀ n],fun i => ?_,fun t => ?_⟩
  · have eq (z : ℂ) (hz : -1 < z.re) : u z * coeff F (p z) i =
        (c 1)⁻¹ * r.value (F.f i).val z := by
      unfold u; rw [r.value_eq (L.form _),hc' z hz i,mul_assoc,mul_assoc]
    have s' := (Slow.const (c 1)⁻¹).mul (r.slow_value (L.form (F.f i)))
    refine ⟨fun z hz => (s'.diff z hz).congr_of_eventuallyEq ?_,?_⟩
    · exact ((isOpen_lt continuous_const Complex.continuous_re).eventually_mem
        (show z ∈ {w : ℂ | -1 < w.re} from by dsimp; linarith)).mono eq
    · obtain ⟨A,hA,k,m⟩ := s'.bound
      exact ⟨A,hA,k,fun z hz => by rw [eq z (by linarith)]; exact m z hz⟩
  · simp only [u,norm_mul,norm_inv,hc,inv_one,one_mul,mul_one]
    exact (r.boundary t).trans b

end JSP1045.PinkGrowth
#print axioms JSP1045.PinkGrowth.coeff_rep
#print axioms JSP1045.PinkGrowth.coeff_travel
