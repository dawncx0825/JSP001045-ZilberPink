import JSP1045.PrymGraphOpen
import JSP1045.PrymNearNatural

/-! The surviving compact graph class lies on the specialization
relation at the corresponding noncompact point. -/
noncomputable section
set_option maxHeartbeats 340000
namespace JSP1045.Prym.Central
open AlgebraicGeometry CategoryTheory Function Set
open OAI.NumberTheory.Transcendence Betti Cell
open Near

variable {S : Scheme.{0}} {X Y : SFT S} {L : Y.X.Line} {a : Y.X.Raw}
    (D : DoubleCover L (a^2)) (ha : L.Reg a) (i : X ⟶ Y)
    (E : DoubleCover (i.hom.lineMap L) ((i.hom.rawMap a)^2))
    {j : total (X := X) E (ha.pull i.hom) ⟶ total (X := Y) D ha}
    (h : Over D ha i.hom E j.hom) (s : S.pt ℂ)
    {M : Type} [TopologicalSpace M] {p : C(M,ℂ)} {d : C(M,M)}
    {P N : Set M} {V : Set ℂ} {ε : ℝ} {C : Corners p d P N}
    (k : (total (X := Y) D ha).pt s ≃ₜ fiber p 0)
    (g : (total (X := X) E (ha.pull i.hom)).pt s ≃ₜ punct p P)
    (comm : ∀ v, (g v).val = (k (j.an s v)).val)

include comm in
lemma puncture_into (z : (pair (glue D ha)).HB s ℚ 1)
    (w : (pair (glue E (ha.pull i.hom))).HB s ℚ 1)
    (eq : pullH ℚ (j.an s) 1 (into D ha s z) = into E (ha.pull i.hom) s w) :
    puncture p P (moved D ha s k z) = moved E (ha.pull i.hom) s g w := by
  let l := Support.inc (show punct p P ⊆ fiber p 0 from diff_subset)
  have q : (fromView k).comp l = (j.an s).comp (fromView g) := by
    apply ContinuousMap.ext
    intro u
    obtain ⟨v,rfl⟩ := g.surjective u
    have c : l (g v) = k (j.an s v) := Subtype.ext (comm v)
    change k.symm (l (g v)) = j.an s (g.symm (g v))
    rw [c,k.symm_apply_apply,g.symm_apply_apply]
  change pullH ℚ l 1 (pullH ℚ (fromView k) 1 (into D ha s z)) =
    pullH ℚ (fromView g) 1 (into E (ha.pull i.hom) s w)
  rw [← pullH_comp_apply,q,pullH_comp_apply,eq]

include h comm in
theorem survival_rel [DiscreteTopology ((nodes (X := Y) D ha).pt s)]
    {x y : (nodes (X := X) E (ha.pull i.hom)).pt s}
    (ne : i.an s ((glue E (ha.pull i.hom)).an s x) ≠ i.an s ((glue E (ha.pull i.hom)).an s y))
    (pa : Path ((glue E (ha.pull i.hom)).an s x) ((glue E (ha.pull i.hom)).an s y))
    (B : C.Comparison V ε) :
    ∃ (z : (pair (glue D ha)).HB s ℚ 1) (w : (pair (glue E (ha.pull i.hom))).HB s ℚ 1),
      forgetB s ℚ 1 (glue D ha) z = 0 ∧ forgetB s ℚ 1 (glue E (ha.pull i.hom)) w = 0 ∧
      w ≠ 0 ∧ B.Rel (B.S (moved D ha s k z)) (moved E (ha.pull i.hom) s g w) := by
  obtain ⟨z,w,hz,hw,nw,q⟩ := open_survival D ha i E h s ne pa
  refine ⟨z,w,hz,hw,nw,?_⟩
  rw [← puncture_into D ha i E s k g comm z w q]
  exact B.embed_puncture _

end JSP1045.Prym.Central
#print axioms JSP1045.Prym.Central.survival_rel
