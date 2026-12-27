import JSP1045.PinkPolarAction
import JSP1045.PinkNeatFree

/-! At a neat level the full arithmetic group fixes the weight −2
coordinates, so the differences of polarizations descend simultaneously. -/
noncomputable section
namespace JSP1045.PinkBridge
open OAI.AlgebraicGeometry.ZilberPink Pink Pink.PointedDomain
open OAI.NumberTheory.Transcendence Groups Matrix QGrp Hodge
attribute [local instance 100] LieRing.ofAssociativeRing

variable (m : PointedDomain) (K : m.Level)

private theorem bottom_compact (p : LieSubquotient m.D.stain ⊥) :
    ∃ C : Set (gl p.n), IsCompact C ∧
      ∀ g ∈ m.moves, g ∈ m.P.charter.inside → p.rep g ∈ C := by
  have v := (m.D.stock m.pt.val).varnish
  obtain ⟨B,b,t⟩ := (m.D.stock m.pt.val).polar (.rad .low) p
  have ker := v.drop.le.trans ((RadLayer.low.slab v).kernel p v)
  have eq : ((m.h m.pt).map p.rep) iDel = 1 := by
    apply (p.rep_eq_one _).mpr
    intro X hx
    rw [v.ad_u _ hx,show (iDel.1 : ℂ) * iDel.2 = 1 by simp [iDel],one_smul]
  refine ⟨_,(gl p.n).closedEmbedding_std.isCompact_preimage
    (PositiveForms.compact b.felt.pos),fun g hg hl => ?_⟩
  exact Polar.unitary (B := B) (y := p.rep g) (h := (m.h m.pt).map p.rep)
    (QGrp.Hom.real_of_plus ker (m.moves_le hg)) (t _ hl) (by rw [eq]; exact Commute.one_right _)

theorem polar_index :
    ∃ S : Subgroup m.P, ZClosed (S : Set m.P) ∧ VLe (m.Gamma K) S ∧
      m.moves ⊓ S ≤ polarMoves m := by
  obtain ⟨p⟩ := RadLayer.low.plate (m.D.varnish m.pt.val).drop
  have vl : VLe (m.Gamma K) (m.P.pts ℤ) := by
    rw [m.Gamma_levelAt K]
    exact (DefinedOver.IsLevel.arithmetic K.property 1).commensurable.vle.trans_le' inf_le_right
  let H := m.Gamma K ⊓ (m.P.charter.inside ⊓ ((gl p.n).pts ℤ).comap p.rep.hom)
  have vi : VLe (m.Gamma K) H :=
    (VLe.of_le le_rfl).inf (vl.trans (m.P.vle_charter.inf p.rep.vle_integral))
  obtain ⟨C,hc,inc⟩ := bottom_compact m p
  have vk : VLe H p.rep.kernel.inside := by
    refine VLe.of_finite_range (fun g : H => p.rep g.val)
      (QGrp.finite_compact _ (fun g => g.property.2.2) hc
        (fun g => inc _ (m.Gamma_moves K g.property.1) g.property.2.1)) ?_
    intro x y e
    apply (p.rep.mem_kernel _).mpr
    rw [map_mul,map_inv,e,inv_mul_cancel]
  refine ⟨m.P.charter.inside ⊓ p.rep.kernel.inside,
    m.P.charter.closed_inside.inter p.rep.kernel.closed_inside,?_,?_⟩
  · exact (vl.trans m.P.vle_charter).inf (vi.trans vk)
  · intro g hg
    refine ⟨hg.1,hg.2.1,?_⟩
    intro X hx
    have eq := (p.rep_eq_one g).mp ((p.rep.mem_kernel g).mp hg.2.2) X hx
    have sub := (p.ker (sub_mem ((p.normal.ad_skin g X).mpr hx) hx)).mp
      (by rw [map_sub,eq,sub_self])
    rwa [QSub.skin_bot,Submodule.mem_bot,sub_eq_zero] at sub

theorem neat_polar (nk : DefinedOver.LevelNeat K.val) : m.Gamma K ≤ polarMoves m := by
  have hn : Neat (m.Gamma K) :=
    (nk 1).mono (by rw [m.Gamma_levelAt]; exact inf_le_right)
  obtain ⟨S,c,v,s⟩ := polar_index m K
  intro g hg
  obtain ⟨n,pos,-,mem⟩ := Subgroup.exists_pow_mem_of_index_ne_zero v (⟨g,hg⟩ : m.Gamma K)
  exact s ⟨m.Gamma_moves K hg, (neat_iff m.P.closed _).mp hn g hg S c n pos mem⟩

#print axioms polar_index
#print axioms neat_polar
end JSP1045.PinkBridge
