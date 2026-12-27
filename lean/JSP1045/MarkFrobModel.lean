import OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces.FrobeniusModels
import OAI.NumberTheory.Transcendence.Geo.Along.Ops

/-! Suppose a lift of geometric Frobenius fixes a base of coefficients.
The special fiber comes from the finite fixed field of q-power, and
its relative Frobenius satisfies the specialization square. -/
noncomputable section
namespace JSP1045.FrobWeight

open AlgebraicGeometry CategoryTheory Polynomial
open OAI.NumberTheory.Transcendence PeriodRelations.EffectivePlaces

variable {p n : ℕ} [Fact p.Prime] {L : Type} [Field L] [CharP L p]

private lemma fixed_field {D : Type} [CommRing D] (f : D →+* L)
    (hn : 0 < n) (h : ∀ a, (f a) ^ (p^n) = f a) :
    ∃ (F : Type) (_ : Field F) (_ : Finite F) (_ : CharP F p)
      (i : F →+* L) (d : D →+* F), PowId F p n ∧ i.comp d = f := by
  let F := (iterateFrobenius L p n).eqLocusField (RingHom.id L)
  have hp : PowId F p n := by
    intro a
    apply F.subtype.injective
    rw [map_pow]
    exact (iterateFrobenius_def ..).symm.trans a.property
  have fin : Finite F := by
    by_contra! hinf
    have eq : (X : Polynomial F) ^ (p^n) = X := by
      apply Polynomial.funext
      intro a
      simp [hp a]
    have d := congrArg Polynomial.natDegree eq
    rw [natDegree_X_pow,natDegree_X] at d
    exact (one_lt_pow₀ (Fact.out : p.Prime).one_lt hn.ne').ne d.symm
  let d : D →+* F := f.codRestrict F (fun a => (iterateFrobenius_def ..).trans (h a))
  exact ⟨F,inferInstance,fin,inferInstance,F.subtype,d,hp,rfl⟩

private lemma split_cart {S T U : Scheme.{0}} {a : S ⟶ T} {b : T ⟶ U}
    {X : SFT S} {Z : SFT U} (c : SFT.Cart (a ≫ b) X Z) :
    ∃ d : SFT.Cart a X (Z.baseChange b), d.hom ≫ (Z.cart b).hom = c.hom := by
  let h := Z.cart b
  have e : c.hom ≫ Z.π = (X.π ≫ a) ≫ b := by rw [c.over,Category.assoc]
  let f := h.pb.lift c.hom (X.π ≫ a) e
  have ef : f ≫ h.hom = c.hom := h.pb.lift_fst ..
  have sq : IsPullback f X.π (Z.baseChange b).π a := by
    refine IsPullback.of_right ?_ (h.pb.lift_snd ..) h.pb
    rw [ef]
    exact c.pb
  exact ⟨⟨f,sq⟩,ef⟩

variable {R D : Type} [CommRing R] [CommRing D]
    {w : R →+* L} {r : D →+* R} {τ : R →+* R}
    {X : SchFT D} {Y : SchFT R} {B : SchFT L}

theorem reduction_frobenius (c : SFT.Cart (Sp.map r) Y X)
    (b : SFT.Cart (Sp.map w) B Y) (e : Sp.map τ ≫ Sp.map r = Sp.map r)
    (hn : 0 < n) (h : ∀ x, w (τ x) ^ (p^n) = w x) (ht : ∀ a, τ (r a) = r a) :
    ∃ F : B ⟶ B, IsFrob p n F ∧ F.hom ≫ b.hom =
      B.X.iterateFrobenius p (B.natCast_zero p (CharP.cast_eq_zero L p)) n ≫
        b.hom ≫ (c.act (Sp.map τ) e).hom := by
  obtain ⟨k,kf,kfin,kp,t,s,hk,eq⟩ := fixed_field (w.comp r) hn
    (fun a => by simpa only [RingHom.comp_apply,ht] using h (r a))
  have comp : Sp.map w ≫ Sp.map r = Sp.map t ≫ Sp.map s := by
    rw [← Sp.map_comp,← Sp.map_comp,eq]
  obtain ⟨d,ed⟩ := split_cart ((b.comp c).cast comp)
  rw [SFT.Cart.cast_hom,SFT.Cart.comp_hom] at ed
  let F := d.liftMap d (ffFrob _ hk)
  refine ⟨F,(isFrob_ffFrob _ hk).cart (d.comm_liftMap d _),?_⟩
  apply c.pb.hom_ext
  · rw [Category.assoc,← ed,← Category.assoc,show F.hom ≫ d.hom =
      d.hom ≫ (ffFrob _ hk).hom from d.liftMap_hom d _,Category.assoc,
      Category.assoc,Category.assoc,c.act_hom,← ed,← Category.assoc]
    rw [show d.hom ≫ (ffFrob _ hk).hom =
      B.X.iterateFrobenius p (B.natCast_zero p (CharP.cast_eq_zero L p)) n ≫ d.hom
      from Scheme.iterateFrobenius_naturality ..,Category.assoc]
  · have eq : (iterateFrobenius L p n).comp (w.comp τ) = w :=
      RingHom.ext fun x => (iterateFrobenius_def ..).trans (h x)
    have qx : B.X.iterateFrobenius p (B.natCast_zero p (CharP.cast_eq_zero L p)) n ≫ B.π =
        B.π ≫ Sp.map (iterateFrobenius L p n) := by
      rw [← Scheme.iterateFrobenius_Sp]
      exact (Scheme.iterateFrobenius_naturality ..).symm
    rw [Category.assoc,b.over,← Category.assoc,F.over,Category.assoc,Category.assoc,
      SFT.Cart.over,← Category.assoc b.hom,b.over,← Category.assoc,← Category.assoc,qx,
      Category.assoc,Category.assoc,← Sp.map_comp,← Sp.map_comp,eq]

end JSP1045.FrobWeight
#print axioms JSP1045.FrobWeight.reduction_frobenius
