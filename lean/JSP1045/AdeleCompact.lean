import JSP1045.AdeleGrading
import JSP1045.AdeleInvariant
import OAI.NumberTheory.Transcendence.Groups.Chevalley.Theorem
import Mathlib.Topology.Sets.Compacts

/-! Recover a compact set of representatives for a reductive group from
a rational orbit stabilization along each ultrafilter of adelic points. -/
noncomputable section
namespace JSP1045.Adelic
open Set Filter Matrix TopologicalSpace
open OAI.AlgebraicGeometry.ZilberPink.Pink
open OAI.NumberTheory.Transcendence Groups Modularity ClassNumber

def CompactReps (G : QGrp) : Prop :=
  ∃ C : Set G.af, IsCompact C ∧ ∀ a : G.af, ∃ g : G.pts ℚ, G.diag g * a ∈ C

variable {G : QGrp} {ι : Type}

lemma compact_of_escape
    (h : ∀ (a : Compacts G.af → G.af) (U : Ultrafilter (Compacts G.af)),
      ∃ C : Set G.af, IsCompact C ∧ ∀ᶠ i in U, ∃ g : G.pts ℚ, G.diag g * a i ∈ C) :
    CompactReps G := by
  by_contra hf
  have bad (C : Compacts G.af) : ∃ a : G.af, ∀ g : G.pts ℚ, G.diag g * a ∉ C := by
    by_contra! e
    exact hf ⟨_,C.isCompact,e⟩
  choose a ha using bad
  obtain ⟨U,hu⟩ := Ultrafilter.exists_le (atTop : Filter (Compacts G.af))
  obtain ⟨C,hC,t⟩ := h a U
  let B : Compacts G.af := ⟨C,hC⟩
  obtain ⟨i,⟨g,hg⟩,hi⟩ := (t.and ((eventually_ge_atTop B).filter_mono hu)).exists
  exact ha i g ((show (B : Set G.af) ⊆ (i : Set G.af) from hi) hg)

lemma rational_translate (p : GL G.n ℚ)
    (hp : GeneralLinearGroup.map (algebraMap ℚ ℂ) p ∈ G.sub) :
    ∃ g : G.pts ℚ, (G.diag g).val = GeneralLinearGroup.map Af.rat p := by
  let g : G.pts ℚ := ⟨⟨_,hp⟩,p,rfl⟩
  have e : coordsLift G.sub ℚ g = p := by
    have h : GeneralLinearGroup.map (algebraMap ℚ ℂ) (coordsLift G.sub ℚ g) =
        GeneralLinearGroup.map (algebraMap ℚ ℂ) p := map_coordsLift _
    exact Units.ext (Matrix.ext fun i j =>
      (algebraMap ℚ ℂ).injective (congrArg (fun x => x.val i j) h))
  exact ⟨g,congrArg (GeneralLinearGroup.map Af.rat) e⟩

lemma compact_of_constant (P : OrbitPresentation G.sub) (U : Ultrafilter ι)
    (a : ι → G.af) (p : ι → GL G.n ℚ)
    (C : Set (GL G.n Af)) (hc : IsCompact C)
    (red : ∀ i, GeneralLinearGroup.map Af.rat (p i) * (a i).val ∈ C)
    (v : P.e.idx G.n → ℂ)
    (e : ∀ᶠ i in U, P.orbitVector (GeneralLinearGroup.map (algebraMap ℚ ℂ) (p i)) = v) :
    ∃ S : Set G.af, IsCompact S ∧ ∀ᶠ i in U, ∃ g : G.pts ℚ, G.diag g * a i ∈ S := by
  obtain ⟨j,hj⟩ := e.exists
  let F (x : GL G.n Af) := (GeneralLinearGroup.map Af.rat (p j))⁻¹ * x
  have cf : Continuous F := continuous_const.mul continuous_id
  refine ⟨_,G.rational.isClosed_afGroup.isClosedEmbedding_subtypeVal.isCompact_preimage
    (hc.image cf),?_⟩
  filter_upwards [e] with i hi
  have hm : GeneralLinearGroup.map (algebraMap ℚ ℂ) ((p j)⁻¹ * p i) ∈ G.sub := by
    rw [map_mul,map_inv]
    exact (P.orbitVector_eq_iff ..).mp (hi.trans hj.symm)
  obtain ⟨g,hg⟩ := rational_translate (G := G) _ hm
  refine ⟨g,_,red i,?_⟩
  change F _ = (G.diag g).val * (a i).val
  rw [hg,map_mul,map_inv,mul_assoc]

end JSP1045.Adelic
#print axioms JSP1045.Adelic.compact_of_escape
#print axioms JSP1045.Adelic.compact_of_constant
