import JSP1045.PinkPurePlane
import JSP1045.PinkPureRescale

/-! Read a rational translate in the moving frame. Scaling by d
converts its lattice of periods to the standard integer lattice. -/
noncomputable section
namespace JSP1045.PinkBridge.CuspPlane
open OAI.AlgebraicGeometry.ZilberPink Pink PointedDomain PurePeriod
open OAI.NumberTheory.Transcendence Groups Analytic Set Filter Topology
open FlagLinePower Disk

variable {m : PointedDomain} {l : m.PureDomainData} {L : FlagLine l.directStage}
    {K J : m.Level} (P : CuspPlane L K) {δ : m.moves} {d : ℝ}

def Period (J : m.Level) (δ : m.moves) (d : ℝ) :=
  ∀ a : P.κ → ℤ, δ * P.d (d • fun i => (a i : ℝ)) * δ⁻¹ ∈ m.deck J

theorem slash_function (hd : 0 < d) (w : P.Period J δ d)
    (n : ℕ) (a : (high L n).formSpace (m.deck J)) :
    ∃ f : (P.κ → ℂ) → ℂ,
      (∀ z ∈ zone P.b (width d P.ε), AnalyticAt ℂ f z ∧
        f z • P.v n (scale P.b d z) = slash (high L n) δ a.val (P.p (scale P.b d z))) ∧
      (∀ z ∈ zone P.b (width d P.ε), ∀ b : P.κ → ℤ, f (z + Disk.shift P.b (fun j => b j)) = f z) ∧
      Soft (principal (zone P.b (width d P.ε))) (fun z => 2 + ‖z‖) f := by
  let M := high L n
  let u : M.formSpace ⊥ := ⟨_,slash_form (g := δ) (M.form a) (by
    intro k hk
    rw [Subgroup.mem_bot.mp hk,mul_one,mul_inv_cancel]
    exact one_mem _)⟩
  obtain ⟨f,e,r⟩ := P.scalar n u
  refine ⟨f ∘ scale P.b d,fun z hz => ⟨((e _ (scale_zone P.b hd hz)).1.comp
    (scale_an P.b d z)),(e _ (scale_zone P.b hd hz)).2⟩,?_,?_⟩
  · intro z hz b
    let y := scale P.b d z
    have hy : y ∈ zone P.b P.ε := scale_zone P.b hd hz
    let t := d • (fun i => (b i : ℝ))
    let k := P.d t
    have h : δ*k*δ⁻¹ ∈ m.deck J := w b
    have eq (x : m.dom) : u.val (k • x) = travel M k (u.val x) := by
      have a' : δ • k • x = (δ*k*δ⁻¹) • δ • x := by rw [mul_smul,inv_smul_smul,mul_smul]
      change travel M δ⁻¹ (a.val (δ • k • x)) = travel M k (travel M δ⁻¹ (a.val (δ • x)))
      rw [a',(M.form a).eqvt _ h]
      change travel M δ⁻¹ (travel M (δ*k*δ⁻¹) _) = _
      rw [← travel_mul,← travel_mul,← mul_assoc,inv_mul_cancel_left]
    simp only [Function.comp_apply,scale_shift]
    apply smul_left_injective ℂ (P.nz n _ (shift_zone P.b hy t))
    dsimp only
    rw [(e _ (shift_zone P.b hy t)).2,P.action n y hy,P.move y hy,
      ← map_smul,(e _ hy).2]
    exact eq _
  · apply r.pull _ ((Soft.const 2).add (scale_soft P.b d).norm)
    exact tendsto_principal.mpr (eventually_principal.mpr fun _ => scale_zone P.b hd)

end JSP1045.PinkBridge.CuspPlane
#print axioms JSP1045.PinkBridge.CuspPlane.slash_function
