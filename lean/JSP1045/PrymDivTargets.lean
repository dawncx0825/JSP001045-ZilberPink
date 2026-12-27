import JSP1045.PrymDivPoly
import JSP1045.PrymDivOpen
import OAI.NumberTheory.Transcendence.Geo.Deligne.BaseChange
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

/-! The prescribed subset consists of all boundary points and all
marked sections. Its formation commutes with base change. -/
noncomputable section
set_option maxHeartbeats 65000
namespace JSP1045.Prym
open AlgebraicGeometry CategoryTheory Scheme Filter Topology Set
open OAI.NumberTheory.Transcendence SFT

variable {S T : Scheme.{0}} {ι : Type} (P : SnPair S) (z : ι → (base S ⟶ P.U))

def targets : Set P.bar.X :=
  (range P.j.hom)ᶜ ∪ ⋃ i, range (z i ≫ P.j).hom

lemma targets_closed [Finite ι] : IsClosed (targets P z) := by
  refine P.j.hom.isOpenEmbedding.isOpen_range.isClosed_compl.union
    (isClosed_iUnion_of_finite fun i => ?_)
  have : IsClosedImmersion ((z i ≫ P.j).hom ≫ P.bar.π) := by
    rw [(z i ≫ P.j).over]; exact inferInstanceAs (IsClosedImmersion (𝟙 S))
  have := IsClosedImmersion.of_comp (z i ≫ P.j).hom P.bar.π
  exact (z i ≫ P.j).hom.isClosedEmbedding.isClosed_range

lemma targets_finite {k : Type} [Field k] (Q : SNC k) [Finite ι]
    (x : ι → (base (Sp k) ⟶ Q.U)) (hd : ∀ t, Q.U.π.rdim t = 1) :
    (targets Q x).Finite :=
  (boundary_finite Q hd).union (finite_iUnion fun _ => finite_range _)

lemma targets_pull {g : T ⟶ S} {Q : SnPair T} (c : SnPair.Cart g Q P)
    {x : ι → (base T ⟶ Q.U)} (hx : ∀ i, (Cart.base g).Comm c.U (x i) (z i)) :
    targets Q x = c.bar.hom ⁻¹' targets P z := by
  unfold targets
  rw [preimage_union,preimage_compl,preimage_iUnion,SnPair.range_pullback c.comm.pb]
  exact congrArg (_ ∪ ·) (iUnion_congr fun i => SnPair.range_pullback ((hx i).comp c.comm).pb)

def liftMarks (g : T ⟶ S) (i : ι) : base T ⟶ (P.baseChange g).U :=
  (Cart.base g).liftMap (P.U.cart g) (z i)

lemma targets_baseChange (g : T ⟶ S) :
    targets (P.baseChange g) (liftMarks P z g) = (P.bar.cart g).hom ⁻¹' targets P z :=
  targets_pull P z (P.cart g) (fun i => Cart.comm_liftMap (Cart.base g) (P.U.cart g) (z i))

lemma targets_project (x : P.bar.X) (hx : x ∈ targets P z) :
    ∃ (V : Scheme.{0}) (i : V ⟶ P.bar.X), Smooth (i ≫ P.bar.π) ∧
      x ∈ range i ∧ range i ⊆ targets P z := by
  rcases hx with hx | hx
  · obtain ⟨l,hl⟩ := not_forall_not.mp (mt (P.range x).mpr hx)
    refine ⟨_,(P.D l).subschemeι,(P.snc.stratum_one l (P.D l).ker_subschemeι).smooth,?_,?_⟩
    · rwa [(P.D l).range_subschemeι]
    · rw [(P.D l).range_subschemeι]
      exact fun y hy => Or.inl fun h => (P.range y).mp h l hy
  · obtain ⟨l,hl⟩ := mem_iUnion.mp hx
    refine ⟨_,(z l ≫ P.j).hom,?_,hl,fun _ hy => Or.inr (mem_iUnion.mpr ⟨l,hy⟩)⟩
    rw [(z l ≫ P.j).over]
    exact inferInstanceAs (Smooth (𝟙 S))

lemma targets_extend {g : T ⟶ S} (hg : DenseRange g)
    {L : P.bar.X.Line} {s : P.bar.X.Raw} (hs : L.Reg s)
    (h : ∀ x ∈ (P.bar.cart g).hom ⁻¹' targets P z,
      ¬ IsUnit ((P.bar.cart g).hom.rawMap s x)) :
    ∀ x ∈ targets P z, ¬ IsUnit (s x) := by
  intro x hx u
  obtain ⟨V,i,_,⟨w,rfl⟩,hi⟩ := targets_project P z x hx
  let U := i ⁻¹ᵁ P.bar.X.unitOpen s
  have hw : w ∈ U := hs.mem_unitOpen.mpr u
  obtain ⟨t,r,hr,e⟩ := hg.exists_mem_open ((i ≫ P.bar.π).isOpenMap _ U.isOpen)
    ((show (U : Set V).Nonempty from ⟨w,hw⟩).image _)
  obtain ⟨q,hq,_⟩ := exists_preimage_of_isPullback (P.bar.cart g).pb (i r) t e
  apply h q (show (P.bar.cart g).hom q ∈ targets P z from hq.symm ▸ hi ⟨r,rfl⟩)
  rw [Hom.isUnit_rawMap,hq]
  exact hs.mem_unitOpen.mp hr

end JSP1045.Prym
#print axioms JSP1045.Prym.targets_extend
