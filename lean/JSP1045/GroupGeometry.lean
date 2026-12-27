import JSP1045.Semiabelian
import OAI.AlgebraicGeometry.ZilberPink.AG.ZProd

/-! Algebraic addition and the irreducibility of connected algebraic subgroups.
The product carries the variety structure of a scheme product. -/
noncomputable section
namespace JSP1045
open AlgebraicGeometry Set OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.AG

variable {G : AGp (Sp ℂ)} (d : G.SemiData)

theorem add_morph : Morph (fun p : Points d × Points d => p.1 + p.2) := by
  refine Morph.mk G.addHom ?_
  intro p
  exact G.addHom_pair (G.rawEquiv _ (p.1 : G.ratPt)) (G.rawEquiv _ (p.2 : G.ratPt))

theorem neg_morph : Morph (fun a : Points d => -a) := by
  refine Morph.mk G.negHom ?_
  intro a
  exact G.negHom_pt (G.rawEquiv _ (a : G.ratPt))

def sumImage (A B : Set (Points d)) : Set (Points d) :=
  (fun p => p.1 + p.2) '' (A ×ˢ B : Set (Points d × Points d))

theorem sum_zi {A B : Set (Points d)} (a : ZI A) (b : ZI B) :
    ZI (sumImage d A B) := (a.prod b).image (add_morph d)

theorem components_eq_on_subgroup (H : AddSubgroup (Points d))
    {A B : Set (Points d)} (a : AG.Comp (↑H) A) (b : AG.Comp (↑H) B)
    {x : Points d} (ha : x ∈ A) (hb : x ∈ B) : A = B := by
  let S := (fun y => y + -x) '' sumImage d A B
  have ir : ZI S := (sum_zi d a.zi b.zi).image (translate_morph d (-x))
  have sh : S ⊆ ↑H := by
    rintro _ ⟨_,⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩,rfl⟩
    exact H.add_mem (H.add_mem (a.subset hu) (b.subset hv)) (H.neg_mem (a.subset ha))
  have asub : A ⊆ S := fun u hu =>
    ⟨u+x, ⟨(u,x),⟨hu,hb⟩,rfl⟩, by simp⟩
  have bsub : B ⊆ S := fun v hv =>
    ⟨x+v, ⟨(x,v),⟨ha,hv⟩,rfl⟩, by simp [add_comm x v]⟩
  exact (a.maximal ir asub sh).trans (b.maximal ir bsub sh).symm

theorem connected_subgroup_zi (H : AddSubgroup (Points d))
    (hc : ZC (H : Set (Points d))) (hk : @IsConnected _ (zar (Points d)) (H : Set (Points d))) :
    ZI (H : Set (Points d)) := by
  classical
  let : TopologicalSpace (Points d) := zar (Points d)
  obtain ⟨A,hA,h0⟩ := exists_mem_comp (show (0 : Points d) ∈ (H : Set (Points d)) from H.zero_mem)
  let I := {B | AG.Comp (H : Set (Points d)) B} \ {A}
  have fin : I.Finite := (finite_comp _).sdiff
  let C := ⋃ B ∈ I, B
  have c : ZC C := zc_biUnion fin fun B h => (show AG.Comp (↑H) B from h.1).zc hc
  have cov : (H : Set (Points d)) ⊆ A ∪ C := by
    intro x hx
    obtain ⟨B,hB,hxB⟩ := exists_mem_comp hx
    by_cases e : B = A
    · exact Or.inl (e ▸ hxB)
    · exact Or.inr (mem_biUnion (show B ∈ I from ⟨hB,e⟩) hxB)
  have ha : (H : Set (Points d)) ⊆ A := by
    intro x hx
    by_contra hn
    have hconn : IsConnected (H : Set (Points d)) := hk
    obtain ⟨y,_,hy,hyC⟩ := isPreconnected_closed_iff.mp hconn.2 A C (hA.zc hc) c cov
      ⟨0,H.zero_mem,h0⟩ ⟨x,hx,(cov hx).resolve_left hn⟩
    obtain ⟨B,hB,hyB⟩ := mem_iUnion₂.mp hyC
    exact hB.2 (components_eq_on_subgroup d H hB.1 hA hyB hy)
  exact (ha.antisymm hA.subset).symm ▸ hA.zi

end JSP1045
