import JSP1045.PinkPureEnlarge
import JSP1045.PinkPolarChart

/-! Arithmetic of simultaneous weight-one unipotent directions. -/
noncomputable section
namespace JSP1045.PinkBridge.PolarPlane
open OAI.AlgebraicGeometry.ZilberPink Pink PointedDomain PurePeriod
open OAI.NumberTheory.Transcendence Groups Matrix Set QGrp
open JSP1045.PinkGrowth
attribute [local instance 100] LieRing.ofAssociativeRing

variable {m : PointedDomain} {ι : Type} [Fintype ι] {n : ι → RealLie m.P}

def dial (n : ι → RealLie m.P) (a : ι → ℝ) : m.moves := by
  refine ⟨τ n (Complex.ofReal ∘ a),m.steam.ex ?_⟩
  apply m.D.stain.clear_le
  apply Submodule.sum_mem
  intro i _
  rw [Function.comp_apply,Complex.coe_smul]
  exact m.P.clear.smul_mem _ (n i).property

lemma dial_one [DecidableEq ι] (n : ι → RealLie m.P) (i : ι) :
    (dial n (Pi.single i 1)).val = m.P.ex (n i).val := by
  change τ n _ = _
  unfold τ
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ ne; simp [Pi.single_eq_of_ne ne]
  · simp

lemma axis_gal {v H : RealLie m.P} (pos : ⁅H,v⁆ = v) {K : m.Level}
    (step : m.P.ex v.val ∈ m.Gamma K) (σ : GalC) :
    m.P.lieGal σ v.val = v.val := by
  have nil := nil_of_unit (show ⁅H.val,v.val⁆ = v.val from congrArg Subtype.val pos)
  have e : twist σ (m.P.ex v.val).val = (m.P.ex v.val).val :=
    mem_subpoints.mp (m.Gamma_rat K step) σ (Fixes.rat σ)
  rw [nil_curve nil] at e
  apply Subtype.ext
  change twist σ v.val.val = v.val.val
  nth_rw 1 [← nilLog_nilExp nil]
  rw [twist_nilLog,e,nilLog_nilExp nil]

lemma axis_ne_one {G : QGrp} {v H : RealLie G} (pos : ⁅H,v⁆ = v) (ne : v ≠ 0) :
    G.ex v.val ≠ 1 := by
  have nil := nil_of_unit (show ⁅H.val,v.val⁆ = v.val from congrArg Subtype.val pos)
  intro h
  have e := congrArg Subtype.val h
  rw [nil_curve nil] at e
  apply ne
  apply Subtype.ext
  apply Subtype.ext
  change v.val.val = 0
  rw [← nilLog_nilExp nil,e]
  exact nilLog_one

lemma dial_rat (H : RealLie m.P) (pos : ∀ i, ⁅H,n i⁆ = n i)
    (v : ∀ i, ∀ σ, m.P.lieGal σ (n i).val = (n i).val) (a : ι → ℚ) :
    dial n (fun i => a i) ∈ m.rats := by
  let X : m.P.lie := ∑ i, (a i : ℂ) • (n i).val
  have h (i) : ⁅H.val,(n i).val⁆ = (n i).val := congrArg Subtype.val (pos i)
  have nil : IsNilpotent X.val := nil_of_unit (H := H.val) (E := X)
    (by simp only [X,lie_sum,lie_smul,h])
  have e : (dial n (fun i => a i)).val = m.P.ex X := by
    change τ n _ = _
    simp [τ,X]
  change (dial n (fun i => a i)).val ∈ m.P.pts ℚ
  rw [e]
  apply mem_subpoints.mpr
  intro σ _
  change twist σ (m.P.ex X).val = _
  rw [nil_curve nil,twist_nilExp]
  exact congrArg nilExp (congrArg Subtype.val (show m.P.lieGal σ X = X from by
    simp only [X,map_sum,map_smulₛₗ,map_ratCast,v]))

lemma dial_enlarge (p : m.Prime) (H : RealLie m.P) (pos : ∀ i, ⁅H,n i⁆ = n i)
    (v : ∀ i, ∀ σ, m.P.lieGal σ (n i).val = (n i).val) (ne : ∀ i, n i ≠ 0) (A : ℝ) :
    ∃ (δ : m.moves) (r : ℝ), δ ∈ m.rats ∧ A < r ∧
      ∀ a, δ * dial n a * δ⁻¹ = dial n (r • a) := by
  have k : ∃ (δ : m.moves) (r : ℝ), δ ∈ m.rats ∧ A < r ∧
      ∀ i, m.P.ad δ.val (n i).val = r • (n i).val := by
    cases isEmpty_or_nonempty ι with
    | inl h => exact ⟨1,A+1,one_mem _,lt_add_one _,fun i => isEmptyElim i⟩
    | inr h =>
      obtain ⟨i⟩ := h
      obtain ⟨δ,r,hδ,hr,e⟩ := expand_generators p (mem_range_self (f := n) i) (ne i)
        (by rintro _ ⟨j,rfl⟩; exact v j) H (by rintro _ ⟨j,rfl⟩; exact pos j) A
      exact ⟨δ,r,hδ,hr,fun j => e _ (mem_range_self _)⟩
  obtain ⟨δ,r,hδ,hr,e⟩ := k
  refine ⟨δ,r,hδ,hr,fun a => Subtype.ext ?_⟩
  change δ.val * τ n (Complex.ofReal ∘ a) * δ.val⁻¹ = τ n (Complex.ofReal ∘ (r • a))
  simp only [τ,← m.P.ex_ad,map_sum,map_smul,e,Function.comp_apply,Pi.smul_apply,smul_eq_mul,
    Complex.ofReal_mul,← Complex.coe_smul,smul_smul]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [mul_comm]

end JSP1045.PinkBridge.PolarPlane
#print axioms JSP1045.PinkBridge.PolarPlane.dial_enlarge
#print axioms JSP1045.PinkBridge.PolarPlane.dial_rat
