import JSP1045.AdeleInvariant
import OAI.NumberTheory.Transcendence.Groups.ClassNumber.TriangularCorrection
import OAI.NumberTheory.Transcendence.MumfordTate.J.Common
import Mathlib.Topology.Algebra.MvPolynomial

/-! Adelic compactness of regular right-invariant changes of frame.
Both the frame and its inverse have polynomial coordinates. -/
noncomputable section
namespace JSP1045.Adelic
open Set Matrix OAI.AlgebraicGeometry.ZilberPink.Pink
open OAI.NumberTheory.Transcendence Groups ClassNumber Modularity
open MvPolynomial (aeval)

variable {G : QGrp}

theorem invariant_compact (F : GL G.n ℂ → GL G.n ℂ)
    (hr : Regular F) (he : EquivariantOver ℚ F)
    (hi : ∀ x (g : G), F (x * g.val) = F x) :
    ∃ C : Set (GL G.n Af), IsCompact C ∧ ∀ (q : GL G.n ℚ) (a : G.af),
      GeneralLinearGroup.map Af.rat q * a.val ∈ glLevel G.n →
      ∃ u : GL G.n ℚ, GeneralLinearGroup.map (algebraMap ℚ ℂ) u =
        F (GeneralLinearGroup.map (algebraMap ℚ ℂ) q) ∧
        GeneralLinearGroup.map Af.rat u ∈ C := by
  have reg : Regular (fun x => glEntries (F x)) := regular_glEntries.comp hr
  have eqv : EquivariantOver ℚ (fun x => glEntries (F x)) := by
    intro σ hs x
    rw [twist_glEntries, he σ hs]
  choose p hp using fun i => (regular_equivariantOver_GL_iff (K := ℚ)).mp
    ⟨regular_pi_iff.mp reg i, equivariantOver_pi_iff.mp eqv i⟩
  have inv (i) (x : GL G.n ℂ) (g : G) :
      aeval (glEntries (x * g.val)) (p i) = aeval (glEntries x) (p i) := by
    rw [hp, hp, hi]
  let A (b : Bool) (x : GL G.n Af) :=
    Matrix.of (fun i j => aeval (glEntries x) (p (b,i,j)))
  have ca (b) : Continuous (A b) := by
    refine continuous_matrix fun i j => ?_
    exact ((MvPolynomial.map (algebraMap ℚ Af) (p (b,i,j))).continuous_eval.comp
      MumfordTate.J.continuous_glEntries).congr (fun x => by
        rw [Function.comp_apply, MvPolynomial.eval_map]; rfl)
  let L (x : GL G.n Af) := (A false x, MulOpposite.op (A true x))
  have cl : Continuous L := (ca false).prodMk (MulOpposite.continuous_op.comp (ca true))
  refine ⟨_, Units.isClosedEmbedding_embedProduct.isCompact_preimage
    (glLevel_isCO.isCompact.image cl),fun q a ha => ?_⟩
  have eval (i) :
      algebraMap ℚ ℂ (aeval (glEntries q) (p i)) =
        glEntries (F (GeneralLinearGroup.map (algebraMap ℚ ℂ) q)) i := by
    rw [← rat_poly_map, hp]
  obtain ⟨u,hu⟩ := (glEntries_map_range (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective
    (F (GeneralLinearGroup.map (algebraMap ℚ ℂ) q))).mpr (fun i => ⟨_,eval i⟩)
  refine ⟨u,hu, GeneralLinearGroup.map Af.rat q * a.val,ha,?_⟩
  have same (i) : aeval (glEntries (GeneralLinearGroup.map Af.rat q * a.val)) (p i) =
      glEntries (GeneralLinearGroup.map Af.rat u) i := by
    rw [invariant_eval (p i) (inv i), glEntries_map, Function.comp_apply]
    apply congrArg Af.rat
    apply (algebraMap ℚ ℂ).injective
    rw [eval, ← hu, glEntries_map]
    rfl
  exact Prod.ext (Matrix.ext fun i j => same (false,i,j))
    (congrArg MulOpposite.op (Matrix.ext fun i j => same (true,i,j)))

theorem correction_compact (P : OrbitPresentation G.sub) (h : G.n → ℤ) :
    ∃ C : Set (GL G.n Af), IsCompact C ∧ ∀ (q : GL G.n ℚ) (a : G.af),
      GeneralLinearGroup.map Af.rat q * a.val ∈ glLevel G.n →
      ∃ u : GL G.n ℚ, GeneralLinearGroup.map (algebraMap ℚ ℂ) u =
        P.correction h (GeneralLinearGroup.map (algebraMap ℚ ℂ) q) ∧
        GeneralLinearGroup.map Af.rat u ∈ C :=
  invariant_compact (G := G) (P.correction h) (P.regular_correction h)
    (fun σ _ q => P.correction_twist h σ q) (P.correction_mul_stabilizer h)

end JSP1045.Adelic
#print axioms JSP1045.Adelic.invariant_compact
#print axioms JSP1045.Adelic.correction_compact
