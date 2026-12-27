import OAI.NumberTheory.Transcendence.Groups.ClassNumber.TriangularCorrection
import OAI.NumberTheory.Transcendence.Groups.Affine.Euclidean
import Mathlib.Order.Filter.Ultrafilter.Basic

/-! Grading an adelic family of reduced bases. The ultrafilter argument
chooses one integral grading for the whole tensor and its splitting. -/
noncomputable section
namespace JSP1045.Adelic
open Set Filter Matrix OAI.NumberTheory.Transcendence Groups ClassNumber

variable {ι : Type} {n : Type} [Fintype n] [DecidableEq n]
variable {G : Subgroup (GL n ℂ)} {w : Weight n} {f : GL n ℂ → ℂ}

abbrev twoC : ℂˣ := Units.mk0 2 (by norm_num)

def LocFinite (v : ι → ℂ) : Prop :=
  ∀ R : ℝ, ∃ S : Set ℂ, S.Finite ∧ ∀ i, ‖v i‖ ≤ R → v i ∈ S

lemma LocFinite.stable {v : ι → ℂ} (l : LocFinite v) (U : Ultrafilter ι)
    {R : ℝ} (b : ∀ᶠ i in U, ‖v i‖ ≤ R) : ∃ z, ∀ᶠ i in U, v i = z := by
  obtain ⟨s,fs,h⟩ := l R
  have e : ∀ᶠ i in U, ∃ z ∈ s, v i = z := b.mono fun i hi => ⟨_,h i hi,rfl⟩
  obtain ⟨z,_,hz⟩ := (Ultrafilter.eventually_exists_mem_iff fs).mp e
  exact ⟨z,hz⟩

def Reduced (q : ι → GL n ℂ) (d : ι → n → ℤ) : Prop :=
  ∃ C : Set (GL n ℂ), IsCompact C ∧ ∀ i, weightDiag (d i) twoC * q i ∈ C

variable {q : ι → GL n ℂ} {d : ι → n → ℤ}

lemma Reduced.control (b : Reduced q d) (hf : IsHomogeneousInvariant G w f) :
    ∃ R : ℝ, ∀ i, (2 : ℝ) ^ w (d i) * ‖f (q i)‖ ≤ R := by
  obtain ⟨C,hc,mem⟩ := b
  obtain ⟨R,hR⟩ := (hc.image hf.regular.continuous_euclidean).isBounded.exists_norm_le
  refine ⟨R,fun i => ?_⟩
  have t := hR _ (mem_image_of_mem f (mem i))
  rw [hf.scale,norm_mul,norm_zpow] at t
  simpa [twoC] using t

lemma Reduced.constant (b : Reduced q d) (U : Ultrafilter ι)
    (hf : IsHomogeneousInvariant G w f) (l : LocFinite (fun i => f (q i)))
    (e : ∃ z, ∀ᶠ i in U, w (d i) = z) : ∃ z, ∀ᶠ i in U, f (q i) = z := by
  obtain ⟨R,hR⟩ := b.control hf
  obtain ⟨k,hk⟩ := e
  apply l.stable U (R := R / 2 ^ k)
  filter_upwards [hk] with i hi
  rw [le_div_iff₀ (by positivity),mul_comm,← hi]
  exact hR i

lemma Reduced.bounded (b : Reduced q d) (U : Ultrafilter ι)
    (hf : IsHomogeneousInvariant G w f) (l : LocFinite (fun i => f (q i)))
    (nz : ¬ ∀ᶠ i in U, f (q i) = 0) :
    ∃ k : ℤ, ∀ᶠ i in U, w (d i) ≤ k := by
  obtain ⟨R,hR⟩ := b.control hf
  by_cases he : ∀ᶠ i in U, 0 ≤ w (d i)
  · have bd : ∀ᶠ i in U, ‖f (q i)‖ ≤ R := by
      filter_upwards [he] with i h
      exact (le_mul_of_one_le_left (norm_nonneg _) (one_le_zpow₀ (by norm_num) h)).trans (hR i)
    obtain ⟨z,hz⟩ := l.stable U bd
    have z0 : z ≠ 0 := by rintro rfl; exact nz hz
    obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (R / ‖z‖) (show (1:ℝ) < 2 by norm_num)
    refine ⟨k,?_⟩
    filter_upwards [hz] with i hi
    have hi' := hR i
    rw [hi] at hi'
    by_contra! hh
    have ht := zpow_le_zpow_right₀ (show (1:ℝ) ≤ 2 by norm_num) hh.le
    rw [zpow_natCast] at ht
    exact (not_lt_of_ge hi') ((div_lt_iff₀ (norm_pos_iff.mpr z0)).mp (hk.trans_le ht))
  · exact ⟨0,(Ultrafilter.eventually_not.mpr he).mono fun i h => le_of_not_ge h⟩

end JSP1045.Adelic
#print axioms JSP1045.Adelic.Reduced.bounded
