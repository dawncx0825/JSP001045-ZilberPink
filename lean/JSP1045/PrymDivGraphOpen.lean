import JSP1045.PrymGraphPortion
import JSP1045.PrymNormalizeExact

/-! Compatibility of the measured cut relation with the two low
weight steps on the open central normalization. -/
noncomputable section
set_option maxHeartbeats 370000
namespace JSP1045.Prym.Central
open AlgebraicGeometry CategoryTheory Function Set
open OAI.NumberTheory.Transcendence Betti Cell
open Near Near.Corners Near.Corners.Comparison

variable {S : Scheme.{0}} {X Y : SFT S} {L : Y.X.Line} {a : Y.X.Raw}
    (D : DoubleCover L (a^2)) (ha : L.Reg a) (i : X ⟶ Y)
    (E : DoubleCover (i.hom.lineMap L) ((i.hom.rawMap a)^2))
    {j : total (X := X) E (ha.pull i.hom) ⟶ total (X := Y) D ha}
    (h : Over D ha i.hom E j.hom) (s : S.pt ℂ)
    {M : Type} [TopologicalSpace M] [T2Space M] {p : C(M,ℂ)} {d : C(M,M)}
    {P N : Set M} {V : Set ℂ} {ε : ℝ} {C : Corners p d P N}
    (k : (total (X := Y) D ha).pt s ≃ₜ fiber p 0)
    (g : (total (X := X) E (ha.pull i.hom)).pt s ≃ₜ punct p P)
    (comm : ∀ v, (g v).val = (k (j.an s v)).val)
    (hd : Involutive d) (e : ∀ x, p (d x) = p x)
    (B : C.Comparison V ε)

include h comm hd e in
theorem rel_forget (z : (pair (glue D ha)).HB s ℚ 1)
    (w : (pair (glue E (ha.pull i.hom))).HB s ℚ 1)
    (rel : B.Rel (B.S (moved D ha s k z)) (moved E (ha.pull i.hom) s g w)) :
    forgetB s ℚ 1 (glue E (ha.pull i.hom)) w =
      pullB s ℚ 1 (singleMap i) (forgetB s ℚ 1 (glue D ha) z) := by
  let he := ha.pull i.hom
  have a : moved E he s g w = puncture p P (moved D ha s k z) :=
    B.embed_inj hd e (rel.trans (B.embed_puncture _).symm)
  let f : C((total E he).pt s, punct p P) := ⟨g,g.continuous⟩
  let l := Support.inc (show punct p P ⊆ fiber p 0 from diff_subset)
  have c : (fromView k).comp (l.comp f) = j.an s := by
    apply ContinuousMap.ext
    intro v
    have r : l (g v) = k (j.an s v) := Subtype.ext (comm v)
    change k.symm (l (g v)) = _
    rw [r,k.symm_apply_apply]
  have q : (fromView g).comp f = ContinuousMap.id _ :=
    ContinuousMap.ext fun v => g.symm_apply_apply v
  have t := congrArg (pullH ℚ f 1) a
  change pullH ℚ f 1 (pullH ℚ (fromView g) 1 (into E he s w)) =
    pullH ℚ f 1 (pullH ℚ l 1 (pullH ℚ (fromView k) 1 (into D ha s z))) at t
  rw [← pullH_comp_apply,q,pullH_id,LinearMap.id_apply,← pullH_comp_apply,
    ← pullH_comp_apply,c] at t
  have br : i ≫ right D ha = right E he ≫ j := by apply SFT.Hom.ext';exact h.plus.symm
  apply (singleB s ℚ 1 X).injective
  rw [singleB_pullB,← right_into,← right_into,t,← pullH_comp_apply,← pullH_comp_apply,
    ← SFT.comp_an,← SFT.comp_an,br]

variable (deck : ∀ v, k ((switch D ha).an s v) = onLevel (U := {(0:ℂ)}) d e (k v))

include h comm hd in
theorem rel_weights
    (one : LinearMap.range (specializeMinus D ha s k e deck B) = (B.logMinus e).ker)
    (zero : (B.logMinus e).range ≤
      (LinearMap.ker (forgetB s ℚ 1 (glue D ha))).map (specializeMinus D ha s k e deck B))
    (u : minusSpace d e ε) (w : (pair (glue E (ha.pull i.hom))).HB s ℚ 1)
    (rel : B.Rel u.val (moved E (ha.pull i.hom) s g w)) :
    (u ∈ (B.logMinus e).range → forgetB s ℚ 1 (glue E (ha.pull i.hom)) w = 0) ∧
    (B.logMinus e u = 0 → forgetB s ℚ 1 (glue E (ha.pull i.hom)) w ∈
      (pullB s ℚ 1 (singleMap i)).range) := by
  constructor
  · intro hu
    obtain ⟨z,hz,rfl⟩ := zero hu
    have eq : forgetB s ℚ 1 (glue D ha) z = 0 := hz
    rw [rel_forget D ha i E h s k g comm hd e B z w rel,eq,map_zero]
  · intro hu
    have mem : u ∈ (B.logMinus e).ker := hu
    rw [← one] at mem
    obtain ⟨z,rfl⟩ := mem
    exact ⟨_,(rel_forget D ha i E h s k g comm hd e B z w rel).symm⟩

end JSP1045.Prym.Central
#print axioms JSP1045.Prym.Central.rel_weights
