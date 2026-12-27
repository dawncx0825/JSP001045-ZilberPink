import JSP1045.PinkBridge
import OAI.AlgebraicGeometry.ZilberPink.AG.Proper
import OAI.AlgebraicGeometry.ZilberPink.AG.Line

/-! Descent of morphisms and invariant regular germs along proper surjections. -/
noncomputable section
namespace JSP1045.PinkBridge
open Set Topology OAI.AlgebraicGeometry.ZilberPink AG
open OAI.NumberTheory.Transcendence Analytic

variable {X Y Z : Type} [Var X] [Var Y] [Var Z]

theorem quotient_regular {q : X → Y} (hq : Morph q) (top : IsQuotientMap q)
    (hn : NormalVar Y) (b : Y → Z) (hb : Morph (fun x => b (q x))) : Morph b := by
  apply (morph_iff_graph hn (top.continuous_iff.mpr hb.continuous)).mpr
  have eq : range (fun x => (q x,b (q x))) = range (fun y => (y,b y)) := by
    ext p
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨q x,rfl⟩
    · rintro ⟨y,rfl⟩
      obtain ⟨x,rfl⟩ := top.surjective y
      exact ⟨x,rfl⟩
  unfold ZKMap
  rw [← eq]
  exact (hq.prodMk hb).zk_range

theorem invariant_germ {q : X → Y} (hq : ProperMorph q) (sur : Function.Surjective q)
    (hn : NormalVar Y) (x : X) (a : X → ℂ) (ha : ∀ z, q z = q x → MorphAt a z)
    (hinv : ∀ z w, q z = q w → a z = a w) :
    ∃ b : Y → ℂ, MorphAt b (q x) ∧ ∀ u, a u = b (q u) := by
  have surj := sur
  choose r hr using surj
  let b := a ∘ r
  have hb (u) : a u = b (q u) := hinv _ _ (hr (q u)).symm
  refine ⟨b,?_,hb⟩
  let U := (q '' {z | MorphAt a z}ᶜ)ᶜ
  have ho : ZO U := (zo_morphAt.compl.image_of_proper hq).compl
  have hx : q x ∈ U := by
    rintro ⟨z,hz,he⟩
    exact hz (ha z he)
  have : Fact (ZLC U) := ⟨ho.zlc⟩
  have : Fact (ZLC (q ⁻¹' U)) := ⟨(ho.preimage hq.morph).zlc⟩
  have top := hq.isProperMap.isClosedMap.isQuotientMap hq.morph.continuous sur
  have mq : Morph (U.restrictPreimage q) :=
    morph_subtype_iff.mpr (hq.morph.comp morph_val)
  refine MorphAt.mk ho hx (quotient_regular mq (top.restrictPreimage_isOpen ho.isOpen)
    (ho.openImm_val.normalVar hn) _ ?_)
  have m : Morph (fun u : q ⁻¹' U => a u.val) := by
    apply Morph.of_morphAt
    intro u
    have hu : MorphAt a u.val := Classical.byContradiction fun bad =>
      u.property ⟨u.val,bad,rfl⟩
    exact hu.comp_morph morph_val
  exact m.congr (fun u => hb u.val)

end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.invariant_germ
