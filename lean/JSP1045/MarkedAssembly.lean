import JSP1045.CosetRank
import JSP1045.MarkInvariant
import JSP1045.ResolutionCover
import JSP1045.MarkLift
import JSP1045.LieImage

/-! Assembly of marked covers from a Betti frame with subgroup periods. -/
noncomputable section
namespace JSP1045
open AlgebraicGeometry Set Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.GeometricPeriods
open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.AG

attribute [local instance] expTheory
variable {G : AGp (Sp ℂ)} (d : G.SemiData) {n : Type} [Fintype n] [DecidableEq n]

namespace HomologyPeriods
variable (P : HomologyPeriods n (LieG G))

/-- Any logarithm of a torsion point is the period of a rational vector. -/
theorem torsion_log (hp : P.RationalPeriods d) (a : LieG G)
    (ht : ∃ m : ℕ, 0 < m ∧ m • expG d a = 0) :
    ∃ b : n → ℂ, IsRationalPoint ℚ b ∧ P.period b = a := by
  obtain ⟨m,hm,he⟩ := ht
  have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  obtain ⟨q,hq,eq⟩ := hp (m • a) (by
    change expG d (m • a) = 0
    rw [map_nsmul,he])
  refine ⟨(m : ℂ)⁻¹ • q,?_,?_⟩
  · intro σ hσ
    funext i
    have e : σ (q i) = q i := congrFun (hq σ hσ) i
    change σ ((m : ℂ)⁻¹ * q i) = (m : ℂ)⁻¹ * q i
    rw [map_mul,map_inv₀,map_natCast,e]
  · rw [map_smul,eq,← Nat.cast_smul_eq_nsmul ℂ,inv_smul_smul₀ hm']

/-- Subtract a logarithm in the direction of the subgroup before lifting
the remaining torsion point. This works for every branch of the logarithm. -/
theorem torsion_coset_log (hp : P.RationalPeriods d)
    {H : AddSubgroup (Points d)} {L : Submodule ℂ (LieG G)}
    (hl : ∀ x ∈ H, ∃ v ∈ L, expG d v = x)
    {t : Points d} (ht : ∃ m : ℕ, 0 < m ∧ m • t = 0)
    {u : LieG G} (hu : expG d u ∈ (fun x => x + t) '' (H : Set (Points d))) :
    ∃ b : n → ℂ, IsRationalPoint ℚ b ∧ u - P.period b ∈ L := by
  obtain ⟨x,hx,he⟩ := hu
  obtain ⟨v,hv,ev⟩ := hl x hx
  have et : expG d (u - v) = t := by rw [map_sub,ev,← he,add_sub_cancel_left]
  obtain ⟨b,hb,eb⟩ := P.torsion_log d hp (u-v) (by rw [et]; exact ht)
  exact ⟨b,hb,by rw [eb, sub_sub_cancel]; exact hv⟩

def markedCover (hp : P.RationalPeriods d) {U : Set (Points d)}
    {X : Type} (v : X → LieG G) (z : X) (h : range (expG d ∘ v) = U)
    (hm : ∀ x, (P.markedMHS (v x)).mt ≤ (P.markedMHS (v z)).mt) :
    MarkedCover d (P.pointRank d) U where
  ι := X
  n := Option n
  u := v
  cover := fun _ hx => h.symm.subset hx
  mem := fun i => h.subset (mem_range_self i)
  π := P.projPeriod
  pr := HomologyPeriods.pr
  M := P.markedMHS ∘ v
  lo := fun i => P.markedMHS_F_low (v i)
  hi := fun i => P.markedMHS_F_high (v i)
  flag := fun i => P.markedMHS_F_zero (v i)
  weight := fun i => (P.markedMHS_W_neg_one (v i)).le
  rank := fun i => P.rank_exp d hp (v i)
  N := (P.markedMHS (v z)).mt
  le := hm
  attained := ⟨z,rfl⟩

end HomologyPeriods

namespace SemiPeriods
variable (D : SemiPeriods n (LieG G) (LieG d.A))

/-- The rational subspaces required of a Betti frame for algebraic subgroups. -/
def HasSubPeriods : Prop :=
  ∀ H : AddSubgroup (Points d), ZC (H : Set (Points d)) →
    @IsConnected _ (zar (Points d)) (H : Set (Points d)) →
    ∀ L : Submodule ℂ (LieG G), (∀ x ∈ H, ∃ v ∈ L, expG d v = x) →
      (∀ v ∈ L, expG d v ∈ H) → finrank ℂ L ≤ dimZ (H : Set (Points d)) →
      ∃ S, D.SubPeriods S L

/-- Generic attainment on the logarithm cover and subgroup periods supply
the comparison data for all closed irreducible subsets simultaneously. -/
theorem hasMarkedCovers [GenericGroup] (hp : D.homology.RationalPeriods d)
    (hs : D.HasSubPeriods d) (Y : Set (Points d)) :
    HasMarkedCovers d (D.homology.pointRank d) Y := by
  intro U _ hi hc
  obtain ⟨x,hx⟩ := hi.nonempty
  have surj : Function.Surjective (expG d) := (good d).exp_surjective (Sp.pt (.id ℂ))
  obtain ⟨u,rfl⟩ := surj x
  obtain ⟨X,v,_,z,h,_,hm⟩ := exists_logCover_generic d hi hc.zlc u hx D.homology
  let C := D.homology.markedCover d hp v z h hm
  refine ⟨C,fun W _ _ _ => C.controls_of_subgroups ?_ W⟩
  intro H hH hk
  obtain ⟨L,hl,he,hd⟩ := lie_image d H hH (connected_subgroup_zi d H hH hk)
  obtain ⟨S,hS⟩ := hs H hH hk L hl he hd
  refine ⟨L,hl,hd,?_⟩
  intro t ht i hu
  obtain ⟨b,hb,eb⟩ := D.homology.torsion_coset_log d hp hl ht hu
  exact hS.mark_lift hb eb

end SemiPeriods
end JSP1045
