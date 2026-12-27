import JSP1045.PrymPolarUniform
import JSP1045.PrymBeam
import JSP1045.PrymBeamPositive
import OAI.NumberTheory.Transcendence.MumfordTate.Spec.Still

/-! A common Betti form for all lifts. The de Rham field at each lift
can change, so we continue the Betti relations in the trivial de Rham model. -/
noncomputable section
namespace JSP1045.Prym.Polar
open Matrix OAI.NumberTheory.Transcendence MumfordTate.Spec.View Groups
  PeriodBounds.MarkedSystems MatrixAnalytic
open scoped Matrix.Norms.Elementwise ComplexOrder

variable {p : ℕ} [Fact p.Prime] {H : Hall}
  {n : Type} [DecidableEq n] [Fintype n] {V : Panel p H n}

def Preserves (V : Panel p H n) (i : ℤ) (B : Matrix n n ℚ) (x : H.Mark) :=
  (V.fiber x).sys.IsPolarization weilParam (line i) (B.map (algebraMap ℚ ℂ))

lemma preserve {x : H.Mark} {i : ℤ} {B : Matrix n n ℚ} {K : IntermediateField ℚ ℂ}
    (h : (data V x K).IsPolarization weilParam ((archTate K).linePow (-i))
      (B.map (algebraMap ℚ ℂ))) : Preserves V i B x := by
  refine ⟨⟨h.isHom.rat,?_,?_⟩,h.posDef⟩
  · exact isRationalPoint_matrix_iff.mpr fun _ _ => isRationalPoint_iff_mem.mpr (by simp)
  · intro t
    have e := h.isHom.comm t
    rw [RSys.lineTwist_T, RSys.linePow_T, map_zpow, gl1_archTate_T, _root_.inv_zpow, _root_.zpow_neg,
      inv_inv] at e
    rw [RSys.lineTwist_T, gl1_line]
    exact e

lemma flat_continues (h : V.Sound) (i : ℤ) (B : Matrix n n ℚ) :
    Continues (H := H) (Preserves V i B) := by
  intro D o c g a W big sub pp z hz
  obtain ⟨y,hy⟩ := nonempty_of_not_isMeagre big
  have q := pp y hy
  let b := B.map (algebraMap ℚ ℂ)
  let T (u : HT) (t : ℂ) := (V.fiber (g t)).action u
  have l (u : HT) : AnalyticOnNhd ℝ (fun t => b * (T u t).val) D :=
    fun t ht => (analyticAt_const (v := b)).matrix_mul (beam_action h a u t ht)
  refine ⟨⟨q.isHom.rat,?_,?_⟩,?_⟩
  · exact isRationalPoint_matrix_iff.mpr fun _ _ => isRationalPoint_iff_mem.mpr (by simp)
  · intro u
    let k := (gl1 ((line i).T u)).val
    have r : AnalyticOnNhd ℝ (fun t => (k • ((T u t).val⁻¹)ᵀ) * b) D := by
      intro t ht
      exact ((analyticAt_const (v := k)).smul
        (((beam_action h a u t ht).matrix_inv (T u t).isUnit).matrix_transpose)).matrix_mul
          analyticAt_const
    have f (t) (e : Preserves V i B (g t)) :
        b * (T u t).val = (k • ((T u t).val⁻¹)ᵀ) * b := by
      have m := e.isHom.comm u
      rw [RSys.lineTwist_T,RSys.dual_T,gl_smul_val,glDual_val,coe_units_inv] at m
      exact m
    rw [RSys.lineTwist_T,RSys.dual_T,gl_smul_val,glDual_val,coe_units_inv]
    exact identity big sub o c (l u) r (fun t ht => f t (pp t ht)) hz
  · exact positive_extend o c (l weilParam) (fun t _ => q.isUnit.mul (T weilParam t).isUnit)
      big sub (fun t ht => (pp t ht).posDef) z hz

theorem common (snd : V.Sound) (i : ℤ)
    (pol : ∀ u, (data V u (field u)).Polarizable weilParam ((archTate (field u)).linePow (-i))) :
    ∃ (B : Matrix n n ℚ) (d : H.A) (b : Matrix n n H.A) (u : H.Mark),
      H.eval u d ≠ 0 ∧ (∀ x, Equation V i B d b x) ∧ ∀ x, Preserves V i B x :=
  uniform snd i pol (Preserves V i) (flat_continues snd i) (fun _ _ => preserve)

end JSP1045.Prym.Polar
#print axioms JSP1045.Prym.Polar.common
