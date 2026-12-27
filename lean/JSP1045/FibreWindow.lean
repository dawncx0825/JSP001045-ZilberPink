import JSP1045.FibreLift
import JSP1045.MarkHallDense

/-! Every nonzero parameter restriction still covers a nonempty open
subset of the prescribed irreducible stratum. -/
noncomputable section
namespace JSP1045.HallTile
open AlgebraicGeometry CategoryTheory Set
open OAI.NumberTheory.Transcendence
open PeriodBounds.MarkedSystems SFT
open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.AG
open BettiFrame.Family
attribute [local instance high] zar

lemma all_of_closed_pts {X : Type} [Var X] {S : Set (model X).X}
    (lc : IsLocallyClosed S) (h : ∀ x : X, supp x ∈ S) : ∀ t, t ∈ S := by
  have test (T : Set (model X).X) (l : IsLocallyClosed T) (n : T.Nonempty) :
      ∃ x : X, supp x ∈ T := by
    obtain ⟨x,hx⟩ := SFT.exists_ratPt_mem n l
    obtain ⟨y,rfl⟩ := (points X).surjective x
    exact ⟨y,hx⟩
  obtain ⟨u,v,op,cl,rfl⟩ := lc
  intro t
  constructor
  · by_contra e
    obtain ⟨x,hx⟩ := test _ op.isClosed_compl.isLocallyClosed ⟨t,e⟩
    exact hx (h x).1
  · by_contra e
    obtain ⟨x,hx⟩ := test _ cl.isOpen_compl.isLocallyClosed ⟨t,e⟩
    exact hx (h x).2

variable {R : Type} [CommRing R]
def basic (r : R) := (Sp R).basicOpen (Sp.adj (𝟙 (Sp R)) r)

lemma basic_pt (r : R) (s : (Sp R).pt ℂ) : s.support ∈ basic r ↔ s.toRingHom r ≠ 0 := by
  rw [basic,Scheme.pt.support_basicOpen_iff_evalΓ,Scheme.pt.evalΓ_adj,isUnit_iff_ne_zero]
  simp

variable {G : AGp (Sp ℂ)} {d : G.SemiData} {H J : Hall} {B : AGp (Sp H.A)}
  {f : Hom J H} {a : AGp.Cart (Sp.map H.a.toRingHom) G B}
  {i : Sp J.A ⟶ B.alg.X} {j : J.Pt → Points d}

lemma window [IsImmersion i] (r : J.A) :
    ∃ W : Set B.alg.X, IsOpen W ∧
      (∀ t, i t ∈ W ↔ t ∈ basic r) ∧ closure (range i) ∩ W ⊆ range i := by
  obtain ⟨U,V,op,cl,e⟩ := i.isLocallyClosed_range
  obtain ⟨T,ot,et⟩ := i.isEmbedding.isInducing.isOpen_iff.mp (basic r).isOpen
  refine ⟨U ∩ T,op.inter ot,fun t => ?_,?_⟩
  · have h : i t ∈ U ∩ V := by rw [← e]; exact ⟨t,rfl⟩
    exact ⟨fun b => by change t ∈ (basic r : Set (Sp J.A)); rw [← et]; exact b.2,
      fun b => ⟨h.1,show t ∈ i ⁻¹' T by rwa [et]⟩⟩
  rw [e]
  exact fun _ h => ⟨h.2.1,closure_minimal inter_subset_right cl h.1⟩

set_option maxHeartbeats 600000 in
theorem Reads.window (h : Reads d f a i j) [IsImmersion i]
    (o : i ≫ B.alg.π = Sp.map f.ψ) (inj : Function.Injective J.a.toRingHom)
    {Z : Set (Points d)} (iz : ZI Z) (cz : ZC Z)
    {x : Points d} (hx : x ∈ Z)
    (ex : i.pt J.a.pt = a.alg.hom.pt (points (Points d) x).val)
    (cl : closure (range i) = closure ((fun y => a.alg.hom (supp y)) '' Z))
    (r : J.A) (nr : r ≠ 0) : ∃ O, ZO O ∧ (Z ∩ O).Nonempty ∧
       Z ∩ O ⊆ j '' (locus f ∩ {z | z r ≠ 0}) := by
  obtain ⟨W,op,iff,ran⟩ := HallTile.window (i := i) r
  let O : Set (Points d) := supp ⁻¹' (a.alg.hom ⁻¹' W)
  have openO : ZO O := (op.preimage a.alg.hom.continuous).preimage supp_isEmbedding.continuous
  have xO : x ∈ O := by
    have ne : J.a.toRingHom r ≠ 0 := (map_ne_zero_iff _ inj).mpr nr
    have a0 : J.a.pt.support ∈ basic r := (basic_pt ..).mpr (by rwa [Sol.toRingHom_pt])
    have k := (iff _).mpr a0
    rw [← Scheme.pt.support_pt,ex,Scheme.pt.support_pt] at k
    exact k
  let S := Z ∩ O
  let : Fact (ZLC S) := ⟨cz.zlc.inter openO.zlc⟩
  have ne : S.Nonempty := ⟨x,hx,xO⟩
  let b := (morph_val (s := S)).arrow.hom ≫ a.alg.hom
  have sub : range b ⊆ range i := by
    rw [range_subset_iff]
    apply all_of_closed_pts (X := ↥S) (S := b ⁻¹' range i)
      (i.isLocallyClosed_range.preimage b.continuous)
    intro y
    change b (supp y) ∈ range i
    rw [show b = _ ≫ _ from rfl,Scheme.Hom.comp_apply,Morph.hom_supp]
    apply ran
    rw [cl]
    exact ⟨subset_closure (mem_image_of_mem _ y.prop.1),y.prop.2⟩
  obtain ⟨p,hp⟩ := PeriodRelations.Varieties.lift_of_range_subset b i sub
  refine ⟨O,openO,ne,h.covers o (S := S) (iz.inter openO ne) p hp ⟨x,hx,xO⟩ ex r ?_⟩
  intro z
  rw [← basic_pt,← iff]
  rw [Scheme.pt.support_pt,← Scheme.Hom.comp_apply,hp]
  change b (supp z) ∈ W
  unfold b
  rw [Scheme.Hom.comp_apply,Morph.hom_supp]
  exact z.prop.2

end JSP1045.HallTile
