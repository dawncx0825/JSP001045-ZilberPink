import JSP1045.PrymLimitMark

/-! Ordinary projected limits determine the rational rows uniquely.
No annihilation condition is required of the second set of rows. -/
noncomputable section
set_option maxHeartbeats 250000
namespace JSP1045.Prym
open Matrix OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients HodgeMetric FlagGeneration.CurveDetection
open Filter _root_.Topology Lattice.Chart
open scoped unitInterval Matrix.Norms.Elementwise
local notation "η" => algebraMap ℚ ℂ
local notation "tail" => 𝓝[>] (0:I)
variable {n m α : Type} [DecidableEq n] [Fintype n]
    {N : Matrix n n ℂ}

private lemma mult_lim {l : Filter α} {f : α → Matrix m n ℂ} {g : α → Matrix n n ℂ}
    {a : Matrix m n ℂ} {b : Matrix n n ℂ}
    (u : Tendsto f l (𝓝 a)) (v : Tendsto g l (𝓝 b)) :
    Tendsto (fun i => f i * g i) l (𝓝 (a*b)) := by
  have c : Continuous (fun p : Matrix m n ℂ × Matrix n n ℂ => p.1 * p.2) :=
    continuous_fst.matrix_mul continuous_snd
  exact ((c.tendsto (a,b)).comp (u.prodMk_nhds v)).congr (fun _ => rfl)

lemma row_zero {l : Filter α} [l.NeBot] {z : α → ℂ}
    (nil : IsNilpotent N) {X : Matrix m n ℂ}
    (t : Tendsto (fun i => X * wave N (z i)) l (𝓝 0)) : X = 0 := by
  have h : ∃ k : ℕ, X * N^k = 0 := by
    obtain ⟨m,hm⟩ := nil
    exact ⟨m,by rw [hm,Matrix.mul_zero]⟩
  obtain ⟨k,h⟩ := h
  induction k generalizing X with
  | zero => simpa using h
  | succ k ih =>
    have kill : X * N = 0 := by
      apply ih
      · have a := (mult_lim t (tendsto_const_nhds (x := N)))
        rw [Matrix.zero_mul] at a
        apply a.congr
        intro i
        open scoped Matrix.Norms.Operator in
          have c : Commute N (wave N (z i)) := ((Commute.refl N).smul_right _).exp_right
        rw [Matrix.mul_assoc,← c.eq,Matrix.mul_assoc]
      rwa [Matrix.mul_assoc,← pow_succ']
    refine tendsto_nhds_unique tendsto_const_nhds (t.congr fun i => ?_)
    rw [wave,exp_fixed_iff (nil.smul _),Matrix.mul_smul,kill,smul_zero]

theorem Regular.row_unique {P : I → GL n ℂ} {z : I → ℂ} (h : Regular P z tail)
    {B D : Matrix m n ℚ} {A : Matrix m n ℂ}
    (k : Tendsto (fun i => B.map η * (P i).val) tail (𝓝 A))
    (l : Tendsto (fun i => D.map η * (P i).val) tail (𝓝 A)) : B = D := by
  have basis := nhdsGT_basis_Ioc_of_exists_gt ⟨(1:I),zero_lt_one⟩
  have := basis.neBot_iff.mpr (fun h => Set.nonempty_Ioc.mpr h)
  obtain ⟨N,nil,U,C,t⟩ := h
  have lim := mult_lim (k.sub l) (Units.continuous_val.tendsto _ |>.comp t.inv)
  rw [sub_self,Matrix.zero_mul] at lim
  have eq : (B.map η - D.map η) * (U⁻¹).val = 0 := by
    apply row_zero (l := tail) (z := z) nil
    apply lim.congr
    intro i
    simp only [Function.comp_apply,waveUnit_neg,_root_.mul_inv_rev,inv_inv,Units.val_mul]
    rw [← Matrix.sub_mul,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ (P i).val,
      Units.mul_inv,Matrix.mul_one]
    rfl
  apply Matrix.map_injective (algebraMap ℚ ℂ).injective
  have v := congrArg (· * U.val) eq
  rw [Matrix.mul_assoc,Units.inv_mul,Matrix.mul_one,Matrix.zero_mul] at v
  exact sub_eq_zero.mp v

end JSP1045.Prym
#print axioms JSP1045.Prym.Regular.row_unique
