import JSP1045.MarkFrobProjective

/-! Positive powers of the chosen geometric Frobenius still give
purity for the same projective variety and the correct Tate twist. -/
noncomputable section
set_option maxHeartbeats 30000
namespace JSP1045.FrobWeight
open AlgebraicGeometry CategoryTheory IsLocalRing
open OAI.NumberTheory.Transcendence Deep PeriodRelations CycleClass
  EffectivePlaces FinitePlaces.EtaleRealization Arith.Local

variable {E : IntermediateField ℚ ℂ} {X : SchFT E} {Y : SchFT ℂ}

lemma lift_power {R L D : Type} [CommRing R] [Field L] [CommRing D]
    {p n : ℕ} {σ : ℂ ≃ₐ[E] ℂ} {j : R →+* ℂ} {w : R →+* L} {τ : R →+* R} {r : D →+* R}
    (e : ∀ y, j (τ y) = σ (j y)) (h : ∀ y, w (τ y) ^ (p^n) = w y)
    (ht : ∀ a, τ (r a) = r a) (m : ℕ) :
    ∃ a : R →+* R, (∀ y, j (a y) = (σ^m) (j y)) ∧
      (∀ y, w (a y) ^ (p^(n*m)) = w y) ∧ (∀ x, a (r x) = r x) := by
  induction m with
  | zero => exact ⟨RingHom.id R,by simp,by simp,fun _ => rfl⟩
  | succ m ih =>
    obtain ⟨a,ea,ha,hta⟩ := ih
    refine ⟨τ.comp a,fun y => ?_,fun y => ?_,fun x => ?_⟩
    · rw [RingHom.comp_apply,e,ea,pow_succ']
      rfl
    · rw [RingHom.comp_apply,Nat.mul_succ,add_comm,pow_add,pow_mul,h,ha]
    · rw [RingHom.comp_apply,hta,ht]

lemma act_power (a : SFT.Cart (Sp.map E.val.toRingHom) Y X) (σ : ℂ ≃ₐ[E] ℂ)
    (m : ℕ) (x : Y.X) :
    (a.act _ (over_field (σ^m))).hom x = (⇑(a.act _ (over_field σ)).hom)^[m] x := by
  induction m with
  | zero =>
    have h : (a.act _ (over_field (σ^0))).hom = 𝟙 _ := by
      apply a.pb.hom_ext
      · rw [a.act_hom,Category.id_comp]
      · rw [SFT.Cart.over,pow_zero,Category.id_comp]
        change Y.π ≫ Sp.map (RingHom.id ℂ) = _
        rw [Sp.map_id, Category.comp_id]
    rw [h]; rfl
  | succ m ih =>
    have h : (a.act _ (over_field (σ^(m+1)))).hom =
        (a.act _ (over_field (σ^m))).hom ≫ (a.act _ (over_field σ)).hom := by
      apply a.pb.hom_ext
      · rw [Category.assoc,a.act_hom,a.act_hom,a.act_hom]
      · rw [Category.assoc,SFT.Cart.over,SFT.Cart.over,← Category.assoc,SFT.Cart.over,
          Category.assoc,← Sp.map_comp,pow_succ]
        rfl
    rw [h,Function.iterate_succ_apply',← ih]; rfl

theorem projective_power_weight [NumberField E] [SmoothGeneric] [EtProperBaseChange.{0}]
    (pur : DyadicPurity) (hX : SP X) (a : SFT.Cart (Sp.map E.val.toRingHom) Y X) :
    ∃ σ : ℂ ≃ₐ[E] ℂ, ∀ m : ℕ, 0 < m →
      ∃ q : ℕ, 1 < q ∧ (cyclotomicCharacter ℂ 2 (σ^m).toRingEquiv).val * q = 1 ∧
      ∀ i : ℤ, PureAction q i (Et.pullQ 2 i (a.act _ (over_field (σ^m))).hom) := by
  obtain ⟨D,_,Z,hZ,⟨b⟩⟩ := projective_model hX
  obtain ⟨p,_,n,σ,i,τ,r,hp,hn,e,h,ht,hr⟩ := choose_prime E D
  let w := residue (integers (Qpbar p))
  have h2 : (2 : res (Qpbar p)) ≠ 0 := by
    simpa using (CharP.cast_ne_zero_of_ne_of_prime (res (Qpbar p))
      (Fact.out : Nat.Prime 2) hp.ne')
  refine ⟨σ,fun m hm => ?_⟩
  obtain ⟨u,eu,hu,htu⟩ := lift_power (σ := σ) e (w := w) h ht m
  have χ := frobenius_character (local_val i) h2 (σ^m).toRingEquiv u eu (w := w) hu
  have hnm := Nat.mul_pos hn hm
  refine ⟨p^(n*m),one_lt_pow₀ (Fact.out : p.Prime).one_lt hnm.ne',χ,fun j => ?_⟩
  let t := E.val.toRingHom.comp D.val.toRingHom
  let c := (a.comp b).cast (show _ = Sp.map t from (Sp.map_comp _ _).symm)
  have hs : Sp.map (σ^m).toAlgHom.toRingHom ≫ Sp.map t = Sp.map t := by
    rw [show Sp.map t = _ from Sp.map_comp _ _,← Category.assoc,over_field]
  rw [act_over a b c rfl _ _ hs]
  intro _
  exact compact_pure hZ (local_val i) hp.ne (pur p hp) eu hnm (w := w) hu htu hr c hs j

end JSP1045.FrobWeight
#print axioms JSP1045.FrobWeight.projective_power_weight
