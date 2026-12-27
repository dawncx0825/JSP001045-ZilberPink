import JSP1045.Semiabelian
import JSP1045.Pink
import OAI.AlgebraicGeometry.ZilberPink.AG.ImmZ

/-! Reduction of the semiabelian target to the geometric comparison in the paper. -/
noncomputable section
namespace JSP1045
open AlgebraicGeometry Set OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.AG

def MixedTarget : Prop :=
  ∀ (S : Type) [Var S] (sp : Set S → Prop) (cm : Set S), Pink.IsMixed S sp cm →
    ∀ V : Set S, ZI V → ZC V → {W | Maximal (Atypical sp V) W}.Finite

def Target : Prop := SemiabelianTarget ∧ MixedTarget

variable {G : AGp (Sp ℂ)} (d : G.SemiData)

/-- Remaining geometry. The difference in dimensions of special closures must
dominate that of the minimum torsion-coset dimensions, for nested irreducibles.
There is no finiteness assumption in this statement. -/
def FibreComparison : Prop :=
  ∃ (P : Type) (_ : Var P) (sp : Set P → Prop) (cm : Set P) (ι : Points d → P),
    Pink.IsMixed P sp cm ∧ ClosedImm ι ∧
      ∀ W U : Set (Points d), ZI W → ZC W → ZI U → ZC U → W ⊆ U →
        cosetDim d U + amplitude sp (ι '' W) ≤ cosetDim d W + amplitude sp (ι '' U)

theorem semi_of_comparison (boundThm : DegreeBound) (comparison : FibreComparison d)
    (V : Set (Points d)) (hi : ZI V) (hc : ZC V) :
    {W | Maximal (Atypical (torsionCoset d) V) W}.Finite := by
  obtain ⟨P,vP,sp,cm,ι,hP,hι,gain⟩ := comparison
  have inj := hι.imm.injective
  have hVc := hc.image hι
  obtain ⟨_,hf⟩ := mixedOptimalFinite boundThm hP (hi.image hι.imm.morph) hVc
  refine Set.Finite.of_injOn (f := Set.image ι) ?_ (image_injective.mpr inj).injOn hf
  intro W hW
  have opt := maximal_coset_optimal d hc hW
  have hWc := opt.zc hc
  refine ⟨opt.irr.image hι.imm.morph, ?_, ?_⟩
  · rw [(hWc.image hι).zcl_eq, inter_eq_left.mpr (image_mono opt.subset)]
  intro B hB hclosed hlt
  have hBV : B ⊆ ι '' V := by rw [← hclosed]; exact inter_subset_right
  have hBc : ZC B := by rw [← hclosed]; exact zc_zcl.inter hVc
  let U := ι ⁻¹' B
  have e : ι '' U = B := image_preimage_eq_of_subset (hBV.trans (image_subset_range _ _))
  have hUi : ZI U := hι.imm.zi_image_iff.mp (e.symm ▸ hB)
  have hUc : ZC U := hBc.preimage hι.imm.morph
  have hUV : U ⊆ V := (image_subset_image_iff inj).mp (e.symm ▸ hBV)
  have hWU : W ⊂ U := by
    refine ⟨image_subset_iff.mp hlt.1, fun h => hlt.2 ?_⟩
    exact e ▸ image_mono h
  have lt := opt.lt U hUi (by rw [hUc.zcl_eq, inter_eq_left.mpr hUV]) hWU
  have le := gain W U opt.irr hWc hUi hUc hWU.1
  rw [← e, hι.imm.dimZ_image, hι.imm.dimZ_image]
  omega

/-- A reduction only. The second input is unproved. -/
theorem reduction (boundThm : DegreeBound)
    (compare : ∀ (G : AGp (Sp ℂ)) (d : G.SemiData), FibreComparison d) :
    Target := by
  constructor
  · exact fun G d => semi_of_comparison d boundThm (compare G d)
  · exact fun _ _ _ _ h _ hi hc => mixedMaximalFinite boundThm h hi hc

end JSP1045
