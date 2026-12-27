import JSP1045.PinkPureCorrect
import JSP1045.PinkPureDialBase
import JSP1045.PinkPolarTorus

/-! Restore real translations to the corrected imaginary word. -/
noncomputable section
namespace JSP1045.PinkGrowth
open OAI.AlgebraicGeometry.ZilberPink Pink Hodge PointedDomain PurePeriod
open OAI.NumberTheory.Transcendence Groups Matrix Analytic Set Filter Topology
open scoped PointedDomain Matrix.Norms.Operator Plot RealApproximation Satin
open scoped OAI.NumberTheory.Transcendence.PeriodRelations.ZetaDeterminant
open JSP1045.PinkBridge.PolarPlane
attribute [local instance 100] LieRing.ofAssociativeRing

variable {m : PointedDomain} {G : QGrp} {ι α : Type} [Fintype ι] [Fintype α]

def firstRe (u : ι ⊕ α → ℂ) (i : ι) : ℂ := (u (.inl i)).re

lemma firstRe_slide (u : ι ⊕ α → ℂ) (a : ι → ℝ) :
    firstRe (u + slide α a) = (Complex.ofReal ∘ a) + firstRe u := by
  funext i
  simp [firstRe,slide,add_comm]

lemma firstRe_poly {ε : ℝ} :
    Soft (principal (area ι α ε)) (fun u => 2 + ‖u‖) firstRe := by
  apply Soft.pi
  intro i
  apply Soft.self.of_le
  refine .of_forall fun x => ?_
  rw [firstRe,Complex.norm_real,Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans ((norm_le_pi_norm x _).trans
    (le_add_of_nonneg_left (by norm_num)))

lemma firstRe_ex {n : ι → RealLie G} (pair : ∀ i j, ⁅n i,n j⁆ = 0)
    (u : ι ⊕ α → ℂ) :
    τ n (firstRe u) * G.ex (Complex.I • (imWord n u).val) = τ n (u ∘ Sum.inl) := by
  let a (i : ι) := (u (.inl i)).im * Complex.I
  have e : (u ∘ Sum.inl) = firstRe u + a := funext fun i => (Complex.re_add_im _).symm
  rw [e,τ_add pair]
  congr 1
  unfold τ
  have h : (imWord n u).val = ∑ i, (u (.inl i)).im • (n i).val :=
    map_sum (RealLie G).toSubmodule.subtype (fun i => (u (.inl i)).im • n i) _
  rw [h,Finset.smul_sum]
  exact congrArg G.ex (Finset.sum_congr rfl fun i _ => by
    rw [← Complex.coe_smul,smul_smul,mul_comm])

theorem Adjustable.realize (A : AtHodge (m.h m.pt)) {ρ : ℝ} (adj : Adjustable A ρ)
    (_p : m.Prime) (S : Side m α) {ε : ℝ} {n : ι → RealLie m.P}
    (pair : ∀ i j, ⁅n i,n j⁆ = 0) (H : RealLie m.P) (pos : ∀ i, ⁅H,n i⁆ = n i)
    (w : (ι ⊕ α → ℂ) → m.P.pts ℝ) (y : (ι ⊕ α → ℂ) → RealLie m.P)
    (cw : ContinuousOn w (area ι α ε))
    (cy : ContinuousOn (fun u => A.J (y u)) (area ι α ε))
    (wm : ∀ u ∈ area ι α ε, (w u).val ∈ m.moves)
    (ws : ∀ u ∈ area ι α ε, ∀ a : ι → ℝ, w (u+slide α a) = w u)
    (ys : ∀ u ∈ area ι α ε, ∀ a : ι → ℝ, y (u+slide α a) = y u)
    (wy : ∀ u ∈ area ι α ε, ∃ k ∈ (m.h m.pt).dawn, (w u).val =
      m.P.ex (Complex.I • (y u).val) * (S.s (u ∘ Sum.inr)).val * k)
    (comm : ∀ u ∈ area ι α ε, ∀ i, ⁅y u,n i⁆ = 0)
    (small : ∀ u ∈ area ι α ε, ‖A.J (move (w u) (imWord n u - y u))‖ < ρ)
    (lw : Soft (principal (area ι α ε)) (fun u => 2 + ‖u‖) (fun u => m.P.mat (w u).val))
    (rw' : Soft (principal (area ι α ε)) (fun u => 2 + ‖u‖) (fun u => m.P.mat (w u).val⁻¹)) :
    ∃ g, RealLift n S.s g ε := by
  classical
  obtain ⟨f,c,h,t,k,a,b⟩ := Adjustable.correct A adj S w y cw cy wm ws ys wy comm small lw rw'
  let U := area ι α ε
  let T (u : ι ⊕ α → ℂ) := τ n (firstRe u)
  have l (u : ι ⊕ α → ℂ) : T u ∈ m.moves :=
    (dial n (fun i => (u (.inl i)).re)).property
  let g (u : ι ⊕ α → ℂ) : m.moves :=
    if hu : u ∈ U then ⟨T u * f u,mul_mem (l u) (h _ hu)⟩ else 1
  have eg (u : ι ⊕ α → ℂ) (hu : u ∈ U) : (g u).val = T u * f u := by
    simp only [g,dite_eq_left hu]
  refine ⟨g,?_,?_,?_,?_,?_⟩
  · have c₀ : Continuous (firstRe (ι := ι) (α := α)) := by unfold firstRe; fun_prop
    have ct : Continuous T := (continuous_iff_continuousAt.mpr
      (fun z => (τ_hol n z).continuousAt)).comp c₀
    exact Topology.IsInducing.subtypeVal.continuousOn_iff.mpr ((ct.continuousOn.mul c).congr eg)
  · intro u hu
    obtain ⟨j,hj,ej⟩ := k u hu
    refine ⟨j,hj,?_⟩
    rw [eg u hu,ej,← mul_assoc,← mul_assoc]
    unfold T
    rw [firstRe_ex pair]
  · intro u hu r
    rw [eg _ (area_slide _ hu _),eg _ hu,t _ hu]
    unfold T
    rw [firstRe_slide,τ_add pair,mul_assoc]

  · apply ((τ_soft H pos firstRe_poly).matmul a).congr
    refine eventually_principal.mpr fun u hu => ?_
    change _ = m.P.mat (g u).val
    rw [eg u hu,m.P.mat_mul]
  · apply (b.matmul (τ_soft_inv H pos firstRe_poly)).congr
    refine eventually_principal.mpr fun u hu => ?_
    change _ = m.P.mat (g u).val⁻¹
    rw [eg u hu,_root_.mul_inv_rev,m.P.mat_mul]

end JSP1045.PinkGrowth
#print axioms JSP1045.PinkGrowth.Adjustable.realize
