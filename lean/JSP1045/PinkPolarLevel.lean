/-
SPDX-License-Identifier: Apache-2.0
The continuity proof follows OpenAI/math, commit
25d68c071b4859f800ddbe07a3d51f37830104d2,
OAI/AlgebraicGeometry/ZilberPink/Pink/AlgebraPoints.lean, cont_eval.
-/
import JSP1045.PinkPolarArithmetic

/-! Congruences for rational regular functions, without requiring them
to come from homomorphisms of groups. -/
noncomputable section
namespace JSP1045.PinkBridge
open OAI.AlgebraicGeometry.ZilberPink Pink Pink.PointedDomain
open OAI.NumberTheory.Transcendence Groups Matrix QGrp Modularity Set Filter Topology
variable {G : QGrp}

private abbrev RatReg (G : QGrp) := modelCoords ℚ (G.sub : Set (GL G.n ℂ))
private abbrev evalAt {R : Type} [CommRing R] [Algebra ℚ R] (g : G.ptsOn R) :=
  modelPoints.eval (R := ℚ) (A := R) (s := (G.sub : Set (GL G.n ℂ))) g

private lemma evalAt_cont (t : RatReg G) :
    Continuous (fun x : G.af => evalAt (G := G) x t) := by
  obtain ⟨P,rfl⟩ := modelCoords.surjective_subst ℚ _ t
  change Continuous (fun x : modelPoints ℚ (G.sub : Set (GL G.n ℂ)) Af =>
    modelPoints.eval x (modelCoords.subst ℚ _ P))
  simp only [modelPoints.eval_subst]
  simp only [MvPolynomial.aeval_def, ← MvPolynomial.eval_map]
  exact (MvPolynomial.map (algebraMap ℚ Af) P).continuous_eval.comp
    (MumfordTate.J.continuous_glEntries.comp continuous_subtype_val)

private lemma evalAt_rat {R : Type} [CommRing R] [Algebra ℚ R] (t : RatReg G) (x : G.pts ℚ) :
    evalAt (G := G) (G.post (Algebra.ofId ℚ R) (G.ratToPts x)) t =
    algebraMap ℚ R (evalAt (G := G) (G.ratToPts x) t) := by
  exact DFunLike.congr_fun (modelPoints.eval_post (Algebra.ofId ℚ R)
    (s := (G.sub : Set (GL G.n ℂ))) (G.ratToPts x)) t

private lemma evalAt_cx (t : RatReg G) (x : G.pts ℚ) :
    algebraMap ℚ ℂ (evalAt (G := G) (G.ratToPts x) t) = t.val x.val := by
  rw [← evalAt_rat,G.post_rat]
  exact DFunLike.congr_fun (modelPoints.eval_of (R := ℚ) (s := (G.sub : Set (GL G.n ℂ))) x.val) t

def DivisibleBy (d : ℕ) (z : ℂ) := ∃ a : ℤ, z = (d : ℂ) * (a : ℂ)

theorem regular_shrink {ι : Type} [Finite ι] (f : ι → G → ℂ)
    (reg : ∀ i, Regular (f i)) (gal : ∀ i σ g, f i (G.gal σ g) = σ (f i g))
    (d : ℕ) (hd : d ≠ 0) {U : Set G.af} (hu : U ∈ 𝓝 1) :
    ∃ K : G.Level, DefinedOver.LevelNeat K.val ∧ (K.val : Set G.af) ⊆ U ∧
      ∀ g : G.pts ℚ, G.diag g ∈ K.val → ∀ i, DivisibleBy d (f i g.val - f i 1) := by
  have rat (i) : RationalOn ℚ (f i) := by
    refine rationalOn_iff.mpr fun σ _ x y h => ?_
    have e : G.gal σ x = y := Subtype.ext h
    rw [← e,gal]
    rfl
  let t (i) : RatReg G := ⟨f i,by
    rw [RatReg,G.rational.modelCoords_eq_rcoords]; exact mem_rcoords_iff.mpr ⟨reg i,rat i⟩⟩
  let F (i) (u : G.af) := (algebraMap ℚ Af) ((d : ℚ)⁻¹) *
    (evalAt (G := G) u (t i) - evalAt (G := G) (1 : G.af) (t i))
  have ne : ∀ᶠ u in 𝓝 (1 : G.af), ∀ i, F i u ∈ Af.O := by
    refine eventually_all.mpr fun i => ?_
    have cf : Continuous (F i) :=
      continuous_const.mul ((evalAt_cont (t i)).sub continuous_const)
    exact (Af.isOpen_O.preimage cf).mem_nhds (by simp [F])
  obtain ⟨K,nk,hk⟩ := QGrp.exists_small_neat (inter_mem hu ne)
  refine ⟨K,nk,fun _ h => (hk h).1,?_⟩
  intro g hg i
  have h := (hk hg).2 i
  let v (x) := evalAt (G := G) (G.ratToPts x) (t i)
  have eq (x) : evalAt (G := G) (G.diag x) (t i) = algebraMap ℚ Af (v x) :=
    evalAt_rat (t i) x
  have hx : Af.rat ((d : ℚ)⁻¹ * (v g - v 1)) ∈ Af.O := by
    change algebraMap ℚ Af _ ∈ _
    rw [map_mul,map_sub,← eq,← eq,map_one]
    exact h
  obtain ⟨a,ha⟩ := (Af.rat_mem_O _).mp hx
  have ha' : v g - v 1 = (d : ℚ) * a := by
    rw [ha,mul_inv_cancel_left₀ (by exact_mod_cast hd)]
  refine ⟨a,?_⟩
  have e := congrArg (algebraMap ℚ ℂ) ha'
  rw [map_sub,map_mul,map_natCast,map_intCast] at e
  exact ((congrArg₂ (· - ·) (evalAt_cx (t i) g) (evalAt_cx (t i) 1)).symm).trans e

#print axioms regular_shrink
end JSP1045.PinkBridge
