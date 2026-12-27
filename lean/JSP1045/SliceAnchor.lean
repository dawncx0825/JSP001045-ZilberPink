import JSP1045.HallDominance
import JSP1045.MarkFlat

/-! A generically finite dominant chart admits a generic lift of each
generic complex point. Finiteness of one fiber is enough for the argument. -/
noncomputable section
namespace JSP1045.HallTile
open Function Set OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
variable {H J : Hall} {u : Pass J H} {s : H.Pt}

lemma DenseFinite.lift_generic (du : DenseFinite u) (hs : Injective s.toRingHom) :
    ∃ t : J.Pt, u.toHom.pt t = s ∧ Injective t.toRingHom := by
  classical
  let T := u.toHom.pt ⁻¹' {s}
  have ht : T.Finite := du.finite _ (finite_singleton _)
  let := ht.fintype
  by_contra! h
  have bad (t : T) : ∃ a : J.A, a ≠ 0 ∧ t.val a = 0 := by
    by_contra! no
    apply h t.val t.property
    exact (injective_iff_map_eq_zero _).mpr fun x hx => by
      by_contra nx
      exact no x nx hx
  choose a na za using bad
  obtain ⟨b,nb,hb⟩ := du.dense (∏ t, a t) (Finset.prod_ne_zero_iff.mpr fun t _ => na t)
  obtain ⟨r,good,eq⟩ := hb (show s b ≠ 0 from fun e => nb (hs (e.trans (map_zero s).symm)))
  apply good
  change r (∏ t, a t) = 0
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ (⟨r,eq⟩ : T)) (za ⟨r,eq⟩)

set_option maxHeartbeats 640000 in
lemma DenseFinite.generic_field (du : DenseFinite u) (hs : Injective s.toRingHom) :
    ∃ (t : J.Mark) (σ : FractionRing J.A →+* ℂ),
      u.toHom.pt (J.loc t) = s ∧
      σ.comp (algebraMap J.A (FractionRing J.A)) = (J.loc t).toRingHom := by
  obtain ⟨r,hr,inj⟩ := du.lift_generic hs
  obtain ⟨t,rfl⟩ := J.surjective r
  exact ⟨t,IsFractionRing.lift inj,hr,RingHom.ext (IsFractionRing.lift_algebraMap (K := FractionRing J.A) inj)⟩

end JSP1045.HallTile
#print axioms JSP1045.HallTile.DenseFinite.generic_field
