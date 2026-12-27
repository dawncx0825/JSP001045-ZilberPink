/-
SPDX-License-Identifier: Apache-2.0
The common denominator argument is adapted from OpenAI/math, OpenAI and contributors,
25d68c071b4859f800ddbe07a3d51f37830104d2,
lean/OAI/NumberTheory/Transcendence/PeriodBounds/GeometricFamilies/Polarization/Local.lean.
We clear all entries of the bilinear form at once.
-/
import JSP1045.PrymPolarFiber
import OAI.NumberTheory.Transcendence.Geo.RET.Removal

noncomputable section
namespace JSP1045.Prym.Polar
open AlgebraicGeometry Matrix Module
open OAI.NumberTheory.Transcendence Cell MumfordTate Groups PeriodBounds.GeometricFamilies
  PeriodBounds.MarkedSystems BettiFrame

variable {p : ℕ} [Fact p.Prime] {H : Hall}
    {n l : Type} [DecidableEq n] [Fintype n] [DecidableEq l] [Fintype l]

def field (u : H.Mark) := IntermediateField.adjoin ℚ (Set.range (H.eval u))

theorem countable (H : Hall) : Countable H.A := by
  have : Countable H.E := (Module.finBasis ℚ H.E).equivFun.injective.countable
  have : Smooth (SFT.aff H.E H.A).π := HasRingHomProperty.Spec_iff.mpr
    (RingHom.smooth_algebraMap.mpr inferInstance)
  exact Sp.countable_ring (SFT.aff H.E H.A).π

omit [DecidableEq n] in
open scoped IntermediateField.algebraAdjoinAdjoin in
lemma denominator {u : H.Mark} {x : Matrix n n ℂ} (r : IsRationalPoint (field u) x) :
    ∃ d : H.A, H.eval u d ≠ 0 ∧ ∃ b : Matrix n n H.A, b.map (H.eval u) = H.eval u d • x := by
  let s := Set.range (H.eval u)
  let B := Algebra.adjoin ℚ s
  let K := IntermediateField.adjoin ℚ s
  let y (i : n × n) : K :=
    ⟨x i.1 i.2,isRationalPoint_iff_mem.mp (isRationalPoint_matrix_iff.mp r i.1 i.2)⟩
  obtain ⟨d,h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors B) y
  have hb : B ≤ (H.eval u).toRatAlgHom.range := Algebra.adjoin_le (Set.Subset.refl _)
  have lift (i j) : ∃ a, H.eval u a = d.val.val * x i j := by
    obtain ⟨t,e⟩ := h (i,j)
    have e' : t.val = d.val.val * x i j := by
      rw [Algebra.smul_def] at e
      exact congrArg (fun t : K => t.val) e
    rw [← e']
    exact hb t.property
  choose b eb using lift
  obtain ⟨a,ea⟩ := hb d.val.property
  change H.eval u a = d.val.val at ea
  refine ⟨a,?_,Matrix.of b,?_⟩
  · rw [ea]
    exact fun z => nonZeroDivisors.ne_zero d.property (Subtype.ext z)
  · rw [ea]
    exact Matrix.ext eb

def pairing (V : Panel p H n) (i : ℤ) (B : Matrix n n ℚ) (u : H.Mark) : Matrix n n ℂ :=
  (tatePeriodUnit ^ (-i)).val •
    ((V.P u).valᵀ * B.map (algebraMap ℚ ℂ) * (V.P u).val)

lemma formula (V : Panel p H n) (i : ℤ) (B : Matrix n n ℚ) (u : H.Mark)
    (K : IntermediateField ℚ ℂ) :
    (data V u K).dR ((data V u K).dual.lineTwist ((archTate K).linePow (-i)))
      (B.map (algebraMap ℚ ℂ)) = pairing V i B u := by
  rw [RSys.dR,RSys.lineTwist_P,RSys.linePow_P,map_zpow,gl1_archTate_P,
    RSys.dual_P,gl_smul_val,glDual_val,Matrix.smul_mul,Matrix.smul_mul]
  simp only [data,inv_inv,pairing]

theorem witness (V : Panel p H n) (i : ℤ) (u : H.Mark)
    (h : (data V u (field u)).Polarizable weilParam ((archTate (field u)).linePow (-i))) :
    ∃ (B : Matrix n n ℚ) (d : H.A) (b : Matrix n n H.A),
      (data V u (field u)).IsPolarization weilParam ((archTate (field u)).linePow (-i))
        (B.map (algebraMap ℚ ℂ)) ∧
      H.eval u d ≠ 0 ∧ b.map (H.eval u) = H.eval u d • pairing V i B u := by
  obtain ⟨A,p⟩ := h
  obtain ⟨B,rfl⟩ := isRationalPoint_matrix_iff_range.mp p.isHom.rat
  have he := p.isHom.rat_dR
  rw [formula] at he
  obtain ⟨d,hd,b,hb⟩ := denominator he
  exact ⟨B,d,b,p,hd,hb⟩

end JSP1045.Prym.Polar
#print axioms JSP1045.Prym.Polar.witness
