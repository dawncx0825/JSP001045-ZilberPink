/-
SPDX-License-Identifier: Apache-2.0
The passage from a DeltaPool to a CurveInduction is adapted from OpenAI/math,
OpenAI and contributors, Jacobi/Deformation/Thickening.lean at
https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Jacobi/Deformation/Thickening.lean
The displayed étale coordinates include every base coordinate. This extra identity is kept through tilt and localization.
-/
import JSP1045.PrymFixedCoords
import JSP1045.PrymFlexibleAvoid

noncomputable section
set_option maxHeartbeats 320000
namespace JSP1045.Prym
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink AG Jacobi Transport Analytic
open MvPolynomial Function
variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {S : AffineChart E} {κ : Type} [Finite κ] (ι : Type) [Finite ι]

private lemma specialize_fixed {y : κ → S.A} (h : Charted E y)
    (f : MvPolynomial (κ ⊕ ι) E) (ne : f ≠ 0) :
    ∃ z : κ ⊕ ι → S.A, (∀ i, z (.inl i) = y i) ∧ aeval z f ≠ 0 := by
  obtain ⟨c,hc⟩ := not_forall.mp (mt MvPolynomial.funext ne)
  let w := Sum.elim (X (σ := κ) (R := E)) (fun i => C (c (.inr i)))
  let z := fun i => aeval y (w i)
  refine ⟨z,by simp [z,w],fun e => hc ?_⟩
  have q : aeval w f = 0 := h.injective (by rw [map_zero,comp_aeval_apply]; exact e)
  have v : (fun i => aeval (c ∘ Sum.inl) (w i)) = c := by
    funext i; cases i <;> simp [w]
  have m := congrArg (aeval (c ∘ Sum.inl)) q
  rw [comp_aeval_apply,v] at m
  simpa using m

private lemma poly_pool_fixed {y : κ → S.A} (h : Charted E y) :
    ∃ P : DeltaPool S (κ ⊕ ι), Surjective (aevalTower P.x (splice (P.ξ ∘ Sum.inr) P.t)) ∧
      (∀ i, P.x (y i) = P.ξ (.inl i)) ∧ ∀ p q, P.Same p q →
      (∀ i, p (P.ξ (.inr i)) = q (P.ξ (.inr i))) → p = q := by
  obtain ⟨r,l⟩ := h.fork (fun i => X (R := E) (σ := Option (κ ⊕ ι)) (some (.inl i)))
  let z := r.a ∘ X
  refine ⟨⟨r.C,r.s,z none,z ∘ some,?_,?_⟩,?_,r.eqn,?_⟩
  · rw [show splice (z ∘ some) (z none) = z from funext (by rintro (_|_) <;> rfl)]
    exact (charted_X _).map r.a r.et
  · intro f ne
    obtain ⟨w,e,n⟩ := specialize_fixed ι h f ne
    obtain ⟨j,a,s⟩ := l (aeval (splice w 0)) (.id _ _) (by simp [splice,e])
    exact ⟨j,s,by simp [z,a,splice],by rw [comp_aeval_apply]; simpa [z,a,splice]⟩
  · let R := MvPolynomial (Option ι) S.A
    let f : S.A →ₐ[E] R := IsScalarTower.toAlgHom E S.A R
    let v := splice (Sum.elim (f ∘ y) (fun i : ι => (X (some i) : R))) (X none)
    obtain ⟨g,ga,gs⟩ := l (aeval v) f (fun i => by rw [aeval_X];rfl)
    let w := splice (z ∘ some ∘ Sum.inr) (z none)
    let e := aevalTower r.s w
    have ec (x : S.A) : e (g (r.s x)) = r.s x := by
      rw [gs]
      exact aevalTower_C ..
    have eq : e.comp g = AlgHom.id E r.C := by
      apply r.uniq _ _ _ ec
      suffices H : (e.comp g).comp r.a = (AlgHom.id E r.C).comp r.a from DFunLike.congr_fun H
      apply algHom_ext
      rintro (_ | (i | i))
      · change e (g (r.a (X none))) = _
        rw [ga,aeval_X]
        exact aevalTower_X ..
      · change e (g (r.a (X (some (Sum.inl i))))) = _
        rw [← r.eqn]
        exact (ec (y i)).trans (r.eqn i)
      · change e (g (r.a (X (some (Sum.inr i))))) = _
        rw [ga,aeval_X]
        exact aevalTower_X ..
    exact fun x => ⟨g x,DFunLike.congr_fun eq x⟩
  · intro p q k e
    refine r.uniq p q (DFunLike.congr_fun (show p.comp r.a = q.comp r.a from
      algHom_ext ?_)) k.base
    rintro (_|i)
    · exact k.time
    · cases i
      · rename_i i
        exact ((congrArg p (r.eqn i).symm).trans (k.base (y i))).trans (congrArg q (r.eqn i))
      · exact e _

theorem freeBase_fixed {y : κ → S.A} (c : Charted E y) : ∃ B : FreeBase S ι, B.PolynomialBase ∧
    ∀ i, ∃ j, B.x.ψ (y i) = B.ξ j := by
  obtain ⟨P,hp,base,u⟩ := poly_pool_fixed ι c
  let Z := (S.Pt × ℂ) × (ι → ℂ)
  have : _root_.AlgebraicGeometry.Smooth (model Z).π :=
    smooth_prod (smooth_prod inferInstance smooth_complex) (smooth_pi fun _ => smooth_complex)
  have dim (p : Z) : HasDim p (Nat.card (Option (κ ⊕ ι))) := by
    let := Fintype.ofFinite ι
    let := Fintype.ofFinite κ
    simpa [Nat.card_eq_fintype_card,add_right_comm _ 1] using
      ((c.dim p.1.1).prod (pureDim_model ℂ p.1.2)).prod (pureDim_model (ι → ℂ) p.2)
  let X := Sol (algebraMap E ℂ) P.A
  let k : ι → P.A := P.ξ ∘ Sum.inr
  let f : X → Z := fun p => ((p.comp P.x,p P.t),p ∘ k)
  have m (T : Type) [Var T] (p : T → X)
      (a : ∀ r, Morph (fun t => p t r)) : Morph (f ∘ p) :=
    ((into_hall S.H (fun _ => a _)).prodMk (a _)).prodMk
      (morph_pi_iff.mpr fun _ => a _)
  have i : Set.InjOn f {p | p P.t ≠ 0} := by
    intro p hp q _ e
    obtain ⟨⟨x,t⟩,v⟩ := (Prod.mk.inj e).imp Prod.mk.inj id
    exact Sol.equivAlgHom.injective (u _ _ ⟨DFunLike.congr_fun x,t,hp⟩ (congrFun v))
  obtain ⟨j,_⟩ := P.reach 1 one_ne_zero
  have conn := P.chart.connect none (S.a.comp j) dim f m i
  have := P.chart.smooth
  let Y := house P.A conn
  have ne : P.t ≠ 0 := by
    obtain ⟨p,hp⟩ := (P.chart.dense none).nonempty
    exact fun h => hp ((congrArg p h).trans (map_zero p))
  obtain ⟨a⟩ := AffineChart.away (X := Y) ne
  refine ⟨⟨⟨Y,AffineChart.hom P.x,_,P.ξ,P.t,P.chart,?_,a⟩,k,i,dim⟩,hp,fun i => ⟨.inl i,base i⟩⟩
  intro g ng
  obtain ⟨d,x,t,n⟩ := P.reach g ng
  exact ⟨AffineChart.hom d, Hom.ext (RingHom.ext x),t,n⟩


end JSP1045.Prym
#print axioms JSP1045.Prym.freeBase_fixed

end
noncomputable section
set_option maxHeartbeats 340000
namespace JSP1045.Prym.FreeBase
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open OAI.AlgebraicGeometry.ZilberPink AG Jacobi Transport
open MvPolynomial Function

theorem free_fixed_at (H : Hall) (α : Type) [Finite α] :
    ∃ (J : Hall) (e : Pass J H), e.Principal ∧ e.lift J.zero = H.zero ∧
      ∃ B : FreeBase (hallChart J) α, B.PolynomialBase ∧ B.FixedCoords := by
  let := GeometricPeriods.Tin.of_prerequisites
  obtain ⟨J,u,l,pu,ι,fi,t,et⟩ := oriel_etched H.zero
  have h : Charted J.E t :=
    ((etched_iff t).mp et).etale (RingHom.finitePresentation_algebraMap.mpr inferInstance)
  obtain ⟨B,hb,e⟩ := freeBase_fixed α (S := hallChart J) h
  exact ⟨J,u,pu,l,B,hb,ι,inferInstance,t,h,e⟩

open Analytic
variable {J : Hall} {α : Type} [Finite α] (B : FreeBase (hallChart J) α)
theorem restrict_fixed (fixed : B.FixedCoords) (d : B.Y.A) (face : ∀ (j : Hom J B.Y.H), j.ψ B.t = 0 → IsUnit (j.ψ d)) :
    ∃ (C : FreeBase (hallChart J) α) (l : Hom C.Y.H B.Y.H), l.Inlet d ∧ C.x = B.x.comp l ∧
      C.t = l.ψ B.t ∧ C.k = l.ψ ∘ B.k ∧ C.FixedCoords := by
  obtain ⟨j,_,t,_⟩ := B.reach 1 one_ne_zero
  have ne : d ≠ 0 := fun hd => (face j t).ne_zero (hd ▸ map_zero j.ψ)
  obtain ⟨a⟩ := AffineChart.away (X := B.Y) ne
  let y := a.loc.ψ ∘ B.ξ
  let t' := a.loc.ψ B.t
  have chart : Charted J.E (splice y t') := by
    convert B.chart.map (AffineChart.algHom a.loc) a.etale using 2
    funext i; cases i <;> rfl
  have tn : t' ≠ 0 := by
    obtain ⟨p,hp⟩ := (chart.dense none).nonempty
    exact fun h => hp ((congrArg p h).trans (map_zero p))
  obtain ⟨v⟩ := AffineChart.away (X := a.U) tn
  refine ⟨⟨⟨a.U,B.x.comp a.loc,_,y,t',chart,?_,v⟩,a.loc.ψ ∘ B.k,?_,B.dim⟩,
    a.loc,a.inlet,rfl,rfl,rfl,?_⟩
  · intro f hf
    obtain ⟨u,x,z,n⟩ := B.reach f hf
    obtain ⟨g,hg⟩ := a.factor u (face u z)
    subst u
    refine ⟨g,x,z,?_⟩
    have m := MvPolynomial.comp_aeval_apply B.ξ (AffineChart.algHom a.loc) f
    change g.ψ (MvPolynomial.aeval (fun i => (AffineChart.algHom a.loc) (B.ξ i)) f) ≠ 0
    rw [← m]
    exact n
  · intro p hp q hq eq
    exact a.inj (B.independent (x₁ := a.loc.pt p) (x₂ := a.loc.pt q) hp hq eq)

  · obtain ⟨κ,k,t,h,e⟩ := fixed
    refine ⟨κ,k,t,h,?_⟩
    intro i
    change ∃ j : B.ι, a.loc.ψ (B.x.ψ (t i)) = a.loc.ψ (B.ξ j)
    exact ⟨(e i).choose,congrArg a.loc.ψ (e i).choose_spec⟩

end JSP1045.Prym.FreeBase
#print axioms JSP1045.Prym.FreeBase.restrict_fixed
end
noncomputable section
set_option maxHeartbeats 260000
namespace JSP1045.Prym.FreeBase
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open OAI.AlgebraicGeometry.ZilberPink Jacobi Transport
open MvPolynomial Function

variable {H J : Hall} {α : Type} [Finite α]
    {B B' : FreeBase (hallChart H) α}

def FixedLiftUnit (B : FreeBase (hallChart H) α) : Prop :=
  ∀ (a : B.Y.A) (σ : B.Y.A →+* ℂ), σ B.t = 0 → σ a ≠ 0 →
    ∃ (J : Hall) (u : Pass J H) (C : FreeBase (hallChart J) α) (d : Hom C.Y.H B.Y.H),
      u.Principal ∧ u.Pointed ∧ B.Radial C u d ∧ C.Flexible ∧ C.FixedCoords ∧ IsUnit (d.ψ a)

theorem PolynomialBase.fixed_lift_unit (h : B.PolynomialBase) (inj : Injective H.a.toRingHom) :
    B.FixedLiftUnit := by
  intro a σ ht ha
  have : Infinite H.A := Infinite.of_injective _ (algebraMap ℚ H.A).injective
  obtain ⟨p,hp⟩ := (show Surjective B.coords from h) a
  have nz : p ≠ 0 := fun he => ha (by rw [← hp,he,map_zero,map_zero])
  obtain ⟨q,n,c,hq,ne⟩ := split_time p nz
  have pc : eval (splice c 0) p ≠ 0 := by
    cases n with
    | zero => simpa [hq] using ne
    | succ n =>
      exfalso
      apply ha
      rw [← hp,hq,map_mul,map_pow,show B.coords (X none) = B.t from eval₂Hom_X' ..,
        map_mul,map_pow,ht,zero_pow (by omega),zero_mul]
  let := GeometricPeriods.Tin.of_prerequisites
  obtain ⟨K,v,hv,pv⟩ := Pass.inlet _ ((map_ne_zero_iff H.a.toRingHom inj).mpr pc)
  obtain ⟨J,w,pw,lw,F,hf,fixed⟩ := free_fixed_at K α
  let u := v.comp w
  let G := F.tilt (u.ψ ∘ c)
  have u0 : IsUnit (u.ψ (eval (splice c 0) p)) := hv.unit.map w.ψ
  obtain ⟨C,l,hl,cx,ct,ck,align⟩ := G.restrict_fixed fixed (G.special u p) (F.face u c p u0)
  obtain ⟨d,g,e⟩ := h.radial G u
  have hG : G.Flexible := (Flexible.poly hf).tilt _
  refine ⟨J,u,C,d.comp l,hv.principal.comp pw,pv.comp lw,⟨?_,?_,?_⟩,hG.inlet hl cx ct ck,align,?_⟩
  · rw [cx,← Hom.comp_assoc,g.base,Hom.comp_assoc]
  · rw [Hom.comp_ψ,RingHom.comp_apply,g.time,ct]
  · intro i
    rw [Hom.comp_ψ,RingHom.comp_apply,g.free,ck]
    rfl
  · rw [← hp,Hom.comp_ψ,RingHom.comp_apply,e]
    exact hl.unit


theorem FixedLiftUnit.tilt (h : B.FixedLiftUnit) (c : α → H.A) :
    (B.tilt c).FixedLiftUnit := by
  intro a σ ht ha
  obtain ⟨J,u,C,d,op,pt,g,fc,align,unit⟩ := h a σ ht ha
  refine ⟨J,u,C.tilt (u.ψ ∘ c),d,op,pt,⟨g.base,g.time,fun i => ?_⟩,fc.tilt _,align,unit⟩
  change d.ψ (B.x.ψ (c i) + B.t * B.k i) = C.x.ψ (u.ψ (c i)) + C.t * C.k i
  rw [map_add,map_mul,g.time,g.free]
  exact congrArg (· + C.t * C.k i) (RingHom.congr_fun (congrArg Hom.ψ g.base.symm) _)

lemma FixedLiftUnit.inlet (h : B.FixedLiftUnit) {l : Hom B'.Y.H B.Y.H} {r : B.Y.A}
    (hl : l.Inlet r) (x : B'.x = B.x.comp l) (t : B'.t = l.ψ B.t)
    (k : B'.k = l.ψ ∘ B.k) : B'.FixedLiftUnit := by
  intro a σ ht ha
  let := l.ψ.toAlgebra
  have := hl.away
  obtain ⟨n,b,hb⟩ := IsLocalization.Away.surj r a
  change a * l.ψ r ^ n = l.ψ b at hb
  have un : σ (l.ψ r) ≠ 0 := (hl.unit.map σ).ne_zero
  have nz : (σ.comp l.ψ) (b*r) ≠ 0 := by
    rw [RingHom.comp_apply,map_mul,← hb,map_mul,map_mul,map_pow]
    exact mul_ne_zero (mul_ne_zero ha (pow_ne_zero _ un)) un
  obtain ⟨J,u,C,d,op,pt,g,fc,align,w⟩ := h _ _ (by rw [RingHom.comp_apply,← t];exact ht) nz
  rw [map_mul] at w
  obtain ⟨d',rfl⟩ := hl.factor d (isUnit_of_mul_isUnit_right w)
  refine ⟨J,u,C,d',op,pt,⟨by rw [x,Hom.comp_assoc,g.base],by rw [t];exact g.time,
    fun i => by rw [k];exact g.free i⟩,fc,align,?_⟩
  · have wb : IsUnit (d'.ψ (l.ψ b)) := isUnit_of_mul_isUnit_left w
    rw [← hb,map_mul] at wb
    exact isUnit_of_mul_isUnit_left wb

theorem Flexible.fixed_lift_unit (h : B.Flexible) (inj : Injective H.a.toRingHom) :
    B.FixedLiftUnit := by
  induction h with
  | poly a => exact a.fixed_lift_unit inj
  | tilt _ c ih => exact ih.tilt c
  | inlet _ hl x t k ih => exact ih.inlet hl x t k

private lemma remove_fixed_power {A : Type} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    (t : A) (nt : ¬ IsUnit t) (b : A) (hb : b ≠ 0) :
    ∃ n : ℕ, ∃ c : A, b = t^n*c ∧ ¬ t ∣ c := by
  let R : Set (Ideal A) := {I | ∃ n : ℕ, ∃ c : A, b = t^n*c ∧ I = Ideal.span {c}}
  have ne : R.Nonempty := ⟨_,0,b,by simp,rfl⟩
  obtain ⟨_,⟨n,c,hc,rfl⟩,top⟩ := set_has_maximal_iff_noetherian.mpr
    (inferInstanceAs (IsNoetherian A A)) R ne
  refine ⟨n,c,hc,?_⟩
  rintro ⟨d,eq⟩
  have e : b = t^(n+1)*d := by rw [hc,eq,pow_succ,mul_assoc]
  have nd := right_ne_zero_of_mul (show t^(n+1)*d ≠ 0 from e ▸ hb)
  apply top _ (show Ideal.span {d} ∈ R from ⟨_,_,e,rfl⟩)
  rw [lt_iff_le_not_ge,Ideal.span_singleton_le_span_singleton,
    Ideal.span_singleton_le_span_singleton]
  refine ⟨⟨t,eq.trans (mul_comm ..)⟩,?_⟩
  rintro ⟨w,hw⟩
  apply nt
  exact isUnit_iff_exists_inv.mpr ⟨w, (mul_left_cancel₀ nd (by
    rw [← mul_assoc,mul_comm d t,← eq,← hw,mul_one]))⟩

theorem Flexible.fixed_avoid (h : B.Flexible) (inj : Injective H.a.toRingHom)
    (r : B.star.U.A) (hr : r ≠ 0) :
    ∃ (J : Hall) (u : Pass J H) (C : FreeBase (hallChart J) α) (d : Hom C.Y.H B.Y.H)
      (a : Pass C.star.U.H B.star.U.H),
      u.Principal ∧ u.Pointed ∧ B.Radial C u d ∧ C.Flexible ∧ C.FixedCoords ∧ B.Slide C u a ∧
        B.star.loc.comp a.toHom = d.comp C.star.loc ∧ IsUnit (a.ψ r) := by
  have : IsNoetherianRing B.Y.A := Algebra.FiniteType.isNoetherianRing H.E _
  let := B.star.loc.ψ.toAlgebra
  have := B.star.inlet.away
  obtain ⟨n,b,hb⟩ := IsLocalization.Away.surj B.t r
  change r * B.star.loc.ψ B.t ^ n = B.star.loc.ψ b at hb
  have nz : b ≠ 0 := by
    intro e
    rw [e,map_zero] at hb
    exact mul_ne_zero hr (pow_ne_zero _ B.star.inlet.unit.ne_zero) hb
  obtain ⟨σ,hσ⟩ := PrimeTime.point (h.centered inj).1
  have ht := (hσ _).mpr (dvd_refl B.t)
  have nt : ¬ IsUnit B.t := fun w => (w.map σ).ne_zero ht
  obtain ⟨m,c,e,good⟩ := remove_fixed_power B.t nt b nz
  obtain ⟨J,u,C,d,pr,pt,a,hc,fix,un⟩ := h.fixed_lift_unit inj c σ.toRingHom ht (mt (hσ c).mp good)
  obtain ⟨v,slide,comm⟩ := a.onStar
  refine ⟨J,u,C,d,v,pr,pt,a,hc,fix,slide,comm,?_⟩
  have eq : v.ψ (B.star.loc.ψ b) = C.star.loc.ψ (d.ψ b) := RingHom.congr_fun (congrArg Hom.ψ comm) b
  rw [← hb,map_mul] at eq
  apply isUnit_of_mul_isUnit_left (y := v.ψ (B.star.loc.ψ B.t ^ n))
  exact eq.symm ▸ (show IsUnit (C.star.loc.ψ (d.ψ b)) from by
    rw [e,map_mul,map_pow,a.time,map_mul,map_pow]
    exact (C.star.inlet.unit.pow m).mul (un.map _))

end JSP1045.Prym.FreeBase
#print axioms JSP1045.Prym.FreeBase.Flexible.fixed_avoid
