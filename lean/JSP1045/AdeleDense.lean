import JSP1045.AdeleCompact
import OAI.AlgebraicGeometry.ZilberPink.Pink.AdelicMaps
import Mathlib.Topology.Algebra.MvPolynomial

/-! Strong approximation for a group with a polynomial retraction from
affine space. The inverse matrix entries are included in the topology. -/
noncomputable section
namespace JSP1045.Adelic
open Set Matrix Topology OAI.AlgebraicGeometry.ZilberPink.Pink
open OAI.NumberTheory.Transcendence Groups Modularity
open MvPolynomial (aeval comp_aeval_apply)

variable {G : QGrp} {ι : Type}

lemma lift_poly (p : ι → MvPolynomial (Bool × G.n × G.n) ℚ) (r : MvPolynomial ι ℚ)
    (j : Bool × G.n × G.n) (h : ∀ x : G,
      aeval (fun i => aeval (glEntries x.val) (p i)) r = glEntries x.val j) (x : G.af) :
    aeval (fun i => aeval (glEntries x.val) (p i)) r = glEntries x.val j := by
  let F := aeval p r - MvPolynomial.X j
  have hf : F ∈ GLRelations ℚ (G.sub : Set (GL G.n ℂ)) := by
    apply mem_GLRelations.mpr
    intro g hg
    dsimp only [F]
    rw [map_sub, MvPolynomial.aeval_X,comp_aeval_apply,sub_eq_zero]
    exact h ⟨g,hg⟩
  have he := (show x.val ∈ modelPoints ℚ (G.sub : Set (GL G.n ℂ)) Af from x.property) F hf
  dsimp only [F] at he
  rwa [map_sub, MvPolynomial.aeval_X,comp_aeval_apply,sub_eq_zero] at he

theorem dense_of_chart (p : ι → MvPolynomial (Bool × G.n × G.n) ℚ)
    (r : (Bool × G.n × G.n) → MvPolynomial ι ℚ)
    (h : ∀ x : G, ∀ j, aeval (fun i => aeval (glEntries x.val) (p i)) (r j) = glEntries x.val j)
    (k : ∀ t : ι → ℂ, ∃ y : G, ∀ j, aeval t (r j) = glEntries y.val j) :
    DenseRange G.diag := by
  let M (b : Bool) (t : ι → Af) := Matrix.of (fun i j => aeval t (r (b,i,j)))
  have m (b) : Continuous (M b) := by
    refine continuous_matrix fun i j => ?_
    exact (MvPolynomial.map (algebraMap ℚ Af) (r (b,i,j))).continuous_eval.congr
      fun t => by rw [MvPolynomial.eval_map]; rfl
  let L (t : ι → Af) := (M false t, MulOpposite.op (M true t))
  have cl : Continuous L := (m false).prodMk (MulOpposite.continuous_op.comp (m true))
  let B := Units.embedProduct (Matrix G.n G.n Af) ∘ (Subtype.val : G.af → GL G.n Af)
  have eb : IsEmbedding B := Units.isClosedEmbedding_embedProduct.isEmbedding.comp IsEmbedding.subtypeVal
  have eq (t : ι → Af) (x : G.af) (e : ∀ j, aeval t (r j) = glEntries x.val j) :
      L t = B x :=
    Prod.ext (Matrix.ext fun i j => e (false,i,j))
      (congrArg MulOpposite.op (Matrix.ext fun i j => e (true,i,j)))
  let R (s : ι → ℚ) := fun i => Af.rat (s i)
  have dr : DenseRange R := DenseRange.piMap (f := fun _ : ι => Af.rat) fun _ => Af.dense_rat
  have sub : L '' range R ⊆ B '' range G.diag := by
    rintro _ ⟨_,⟨t,rfl⟩,rfl⟩
    obtain ⟨y,hy⟩ := k (fun i => (Algebra.ofId ℚ ℂ) (t i))
    have rat (j) : algebraMap ℚ ℂ (aeval t (r j)) = glEntries y.val j := by
      change (Algebra.ofId ℚ ℂ) (aeval t (r j)) = _
      rw [comp_aeval_apply]
      exact hy _
    obtain ⟨q,hq⟩ := (glEntries_map_range (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective
      y.val).mpr fun j => ⟨_,rat j⟩
    obtain ⟨g,hg⟩ := rational_translate (G := G) q (by rw [hq]; exact y.property)
    refine ⟨_,mem_range_self g,(eq (R t) (G.diag g) ?_).symm⟩
    intro j
    rw [hg,glEntries_map,Function.comp_apply]
    have ht : aeval t (r j) = glEntries q j := by
      apply (algebraMap ℚ ℂ).injective
      rw [rat,← hq,glEntries_map]
      rfl
    rw [← ht]
    exact (comp_aeval_apply t (Algebra.ofId ℚ Af) (r j)).symm
  intro x
  rw [eb.closure_eq_preimage_closure_image,mem_preimage]
  let t (i : ι) := aeval (glEntries x.val) (p i)
  rw [← eq t x (fun j => lift_poly p _ j (fun y => h y j) x)]
  exact closure_mono sub (image_closure_subset_closure_image cl (mem_image_of_mem L (dr t)))

end JSP1045.Adelic
#print axioms JSP1045.Adelic.dense_of_chart
