import JSP1045.PrymDivWholeNode
import JSP1045.PrymNodeCart
import JSP1045.PrymVanPoints

/-! The zero divisor of the chosen section is proper and étale.
Its inverse image in the double cover has finite complex fibers,
even away from the central face. -/
noncomputable section
set_option maxHeartbeats 160000
namespace JSP1045.Prym
open AlgebraicGeometry CategoryTheory Scheme Set IdealSheafData
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi

lemma Transverse.finite_zero {X T : Scheme.{0}} {π : X ⟶ T} [Smooth π] [IsProper π]
    {L : X.Line} {s h : X.Raw} (H : Transverse π L s h) (hd : ∀ x, π.rdim x = 1)
    (b : T.pt ℂ) : {x : X.pt ℂ | π.pt x = b ∧ ¬ IsUnit (s x.support)}.Finite := by
  obtain ⟨I,e⟩ := exists_ideal_line H.sr
  have := H.zero_etale hd I e
  have : DiscreteTopology ((I.subschemeι ≫ π).An b) :=
    H.discrete hd I.subschemeι (Central.zero_raw e) b
  have : Finite ((I.subschemeι ≫ π).An b) := finite_of_compact_of_discrete
  let f : (I.subschemeι ≫ π).An b → X.pt ℂ := fun x => I.subschemeι.pt x.val
  refine (finite_range f).subset ?_
  rintro x ⟨hx,hs⟩
  have hz : x.hom.rawMap s = 0 := by
    rw [← raw_eval,(x.eval_eq_zero_iff s).mpr hs,map_zero]
  obtain ⟨q,hq⟩ := Central.lift_zero e x.hom hz
  let y : I.subscheme.pt ℂ := ⟨q⟩
  have hy : I.subschemeι.pt y = x := Scheme.pt.ext hq
  exact ⟨⟨y,by rw [pt.pt_comp,hy,hx]⟩,hy⟩

lemma RootUniversal.finite_preimage {Y X : Scheme.{0}} {p : Y ⟶ X} {L : X.Line}
    {d : X.Raw} {y : Y.Raw} (r : RootUniversal L d p y) {B : Set (X.pt ℂ)}
    (hB : B.Finite) : (p.pt ⁻¹' B).Finite := by
  have key (a : X.pt ℂ) : {z : Y.pt ℂ | p.pt z = a}.Finite := by
    by_cases h : ∃ z : Y.pt ℂ, p.pt z = a
    · obtain ⟨z,rfl⟩ := h
      apply ((Set.finite_singleton (r.deck.pt z)).insert z).subset
      exact fun w hw => r.pt_alternative w z hw
    · exact Set.finite_empty.subset fun z hz => (h ⟨z,hz⟩).elim
  exact (hB.biUnion (fun a _ => key a)).subset fun z hz => mem_biUnion hz rfl

namespace WholeCover
variable {K J : Hall} {X : Scheme.{0}} {π : X ⟶ Sp K.A}
    {L : X.Line} {s h : X.Raw} {W : BranchSystem L s h π} {u : Pass J K}
    {C : FreeBase (hallChart J) W.ι} (F : WholeCover W u C)

theorem finite_nodes [Smooth π] (hd : ∀ x, π.rdim x = 1) (b : (Sp C.Y.A).pt ℂ) :
    {x : F.curve.π.An b | ¬ IsUnit (F.q.rawMap s (F.D.p x.val.support))}.Finite := by
  have dim (x) := (Scheme.Hom.rdim_baseChange F.pb x).trans (hd _)
  have fin := F.D.universal.finite_preimage (F.transverse.finite_zero dim b)
  refine (fin.preimage (f := fun x : F.curve.π.An b => x.val)
    Subtype.val_injective.injOn).subset ?_
  intro x hx
  refine ⟨?_,?_⟩
  · exact (pt.pt_comp F.D.p F.p x.val).symm.trans x.property
  · erw [pt.support_pt]
    exact hx

end WholeCover
end JSP1045.Prym
#print axioms JSP1045.Prym.WholeCover.finite_nodes
