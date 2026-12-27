import JSP1045.Motive
import JSP1045.Atypical
import OAI.AlgebraicGeometry.ZilberPink.AG.Spaces
import OAI.NumberTheory.Transcendence.MixedTate.AV.GeomProof
import OAI.NumberTheory.Transcendence.MixedTate.AV.CommonAffine
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth

/-! Complex algebraic group points, with the variety structure from the same scheme.
No choice of a splitting of the extension is used. -/
noncomputable section
namespace JSP1045
open AlgebraicGeometry Set
open OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.AG

variable {G : AGp (Sp ℂ)} (d : G.SemiData)

def Points (_d : G.SemiData) := G.ratPt

instance : AddCommGroup (Points d) := inferInstanceAs (AddCommGroup G.ratPt)

include d in
theorem good : G.Good := by
  let := AGp.GeometryTheory.assemblyStep
  exact d.good

instance : Var (Points d) :=
  have := (good d).smooth
  have := Smooth.isReduced G.alg.π
  inferInstanceAs (Var (AG.Space G.alg))

theorem group_irreducible : ZI (univ : Set (Points d)) := by
  have := (good d).smooth
  have := (good d).geo
  have := GeometricallyConnected.connectedSpace_of_subsingleton (f := G.alg.π)
  have := G.alg.π.isIntegral_of_smooth
  rw [← isIrreducible_sch zk_univ, sch_univ]
  change IsIrreducible (univ : Set G.alg.X)
  exact (irreducibleSpace_def G.alg.X).mp inferInstance

theorem translate_morph (t : Points d) : Morph (fun x : Points d => x + t) := by
  refine ⟨G.ratTranslation t, funext fun x => ?_⟩
  have h : ∀ a b : G.ratPt,
      a + b = G.act G (G.ratTranslation b) (Sp.pt (.id ℂ)) a := by
    intro a b
    rw [AGp.act_ratTranslation, AGp.ratMap_id]
  exact h x t

/-- Zariski connected closed algebraic subgroups translated by a torsion point. -/
def torsionCoset (T : Set (Points d)) : Prop :=
  ∃ (H : AddSubgroup (Points d)), ZC (H : Set (Points d)) ∧
    @IsConnected _ (zar (Points d)) (H : Set (Points d)) ∧
    ∃ t : Points d, (∃ n : ℕ, 0 < n ∧ n • t = 0) ∧
      T = (fun x => x + t) '' (H : Set (Points d))

theorem coset_closed {T : Set (Points d)} (h : torsionCoset d T) : ZC T := by
  obtain ⟨H,hH,_,t,_,rfl⟩ := h
  have e : (fun x => x + t) '' (H : Set (Points d)) =
      (fun x => x + -t) ⁻¹' (H : Set (Points d)) := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      simpa using hy
    · intro hx
      exact ⟨x + -t, hx, by simp⟩
  rw [e]
  exact hH.preimage (translate_morph d (-t))

theorem univ_coset : torsionCoset d univ := by
  refine ⟨⊤, zc_univ, ?_, 0, ⟨1,by decide,by simp⟩, ?_⟩
  · let : TopologicalSpace (Points d) := zar (Points d)
    have h : IsIrreducible (univ : Set (Points d)) := group_irreducible d
    exact h.isConnected
  · simp

/-- Dimension of a smallest-dimensional containing torsion coset.
Using the minimum avoids needing a separate intersection theorem. -/
def cosetDim (Z : Set (Points d)) : ℕ :=
  sInf {n | ∃ T, torsionCoset d T ∧ Z ⊆ T ∧ dimZ T = n}

theorem cosetDim_attained (Z : Set (Points d)) :
    ∃ T, torsionCoset d T ∧ Z ⊆ T ∧ dimZ T = cosetDim d Z :=
  Nat.sInf_mem (s := {n | ∃ T, torsionCoset d T ∧ Z ⊆ T ∧ dimZ T = n})
    ⟨_, univ, univ_coset d, subset_univ _, rfl⟩

theorem cosetDim_le {Z T : Set (Points d)} (h : torsionCoset d T) (hz : Z ⊆ T) :
    cosetDim d Z ≤ dimZ T :=
  Nat.sInf_le (s := {n | ∃ T, torsionCoset d T ∧ Z ⊆ T ∧ dimZ T = n}) ⟨T,h,hz,rfl⟩

theorem maximal_coset_optimal {Y Z : Set (Points d)} (hY : ZC Y)
    (h : Maximal (Atypical (torsionCoset d) Y) Z) :
    OptimalFor (cosetDim d) Y Z := by
  obtain ⟨T,hT,hcomp,ht⟩ := h.1
  have hz : Z ⊆ Y := hcomp.subset.trans inter_subset_left
  have hc := hcomp.zc (hY.inter (coset_closed d hT))
  have ha := cosetDim_le d hT (hcomp.subset.trans inter_subset_right)
  refine ⟨hcomp.zi, by rw [hc.zcl_eq, inter_eq_left.mpr hz], ?_⟩
  intro W hW hw hZW
  have hwY : W ⊆ Y := by rw [← hw]; exact inter_subset_right
  obtain ⟨B,hB,hwB,e⟩ := cosetDim_attained d W
  obtain ⟨A,hA,hWA⟩ := hW.exists_comp (subset_inter hwY hwB)
  by_contra! hbad
  have hdim := dimZ_mono hWA
  have hlt : dimZ Y + dimZ B < dimZ A + dimZ (univ : Set (Points d)) := by omega
  exact hZW.2 (hWA.trans (h.2 ⟨_,hB,hA,hlt⟩ (hZW.1.trans hWA)))

def SemiabelianTarget : Prop :=
  ∀ (G : AGp (Sp ℂ)) (d : G.SemiData) (V : Set (Points d)), ZI V → ZC V →
    {W | Maximal (Atypical (torsionCoset d) V) W}.Finite

end JSP1045
