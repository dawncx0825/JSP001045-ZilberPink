import JSP1045.PrymArcRow

/-! Joint convergence of an invertible factor and pointwise convergence
of the projected periods suffice to recover continuity of the rows. -/
noncomputable section
namespace JSP1045.Prym.Fan
open Matrix Filter _root_.Topology Set
open scoped unitInterval Matrix.Norms.Elementwise
local notation "tail" => 𝓝[>] (0:I)

variable {n m : Type} [DecidableEq n] [Fintype n] [Fintype m]
theorem recover {a : I} (R A : I → Matrix m n ℂ)
    (P : I × I → GL n ℂ) (C : GL n ℂ)
    (c : Tendsto P ((𝓝 a) ×ˢ tail) (𝓝 C)) (h : ContinuousAt A a)
    (t : ∀ s, Tendsto (fun i => R s * (P (s,i)).val) tail (𝓝 (A s)))
    (e : R a * C.val = A a) : ContinuousAt R a := by
  have basis := nhdsGT_basis_Ioc_of_exists_gt ⟨(1:I),zero_lt_one⟩
  have := basis.neBot_iff.mpr (fun h => Set.nonempty_Ioc.mpr h)
  have cont : Continuous (fun p : Matrix m n ℂ × GL n ℂ => p.1 * p.2⁻¹.val) :=
    continuous_fst.matrix_mul (Units.continuous_val.comp continuous_snd.inv)
  intro u hu
  have eu : A a * C⁻¹.val = R a := by rw [← e,Matrix.mul_assoc,Units.mul_inv,Matrix.mul_one]
  have g : ∀ᶠ p in (𝓝 (A a)) ×ˢ (𝓝 C), p.1 * p.2⁻¹.val ∈ u := by
    rw [← nhds_prod_eq]
    exact (cont.tendsto _).eventually (show u ∈ 𝓝 (A a * C⁻¹.val) by rw [eu];exact hu)
  obtain ⟨f,hf,g,hg,k⟩ := eventually_prod_iff.mp g
  obtain ⟨v,hv,k'⟩ := mem_nhds_iff.mp (show {x | f x} ∈ 𝓝 (A a) from hf)
  obtain ⟨d,hd,w,hw,j⟩ := eventually_prod_iff.mp (c.eventually hg)
  change ∀ᶠ s in 𝓝 a, R s ∈ u
  filter_upwards [h.eventually (k'.1.mem_nhds k'.2),hd] with s hs ds
  obtain ⟨i,wi,fi⟩ := (hw.and ((t s).eventually (k'.1.mem_nhds hs))).exists
  have r := k (hv fi) (j ds wi)
  rwa [Matrix.mul_assoc,Units.mul_inv,Matrix.mul_one] at r

end JSP1045.Prym.Fan
#print axioms JSP1045.Prym.Fan.recover
